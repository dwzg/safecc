-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Elab.Link
import safecc.Front.Wide.Text
import safecc.Front.Wide.Trans

/-!
# 64-bit integers on RV32, with run-time checks

The lowering of `safecc.Front.Wide` for the compiler with run-time checks
(`safecc.Compiler.compileChecked`). The operations whose behaviour the
standard leaves undefined on some operands (§6.5p5, §6.5.5p5, §6.5.5p6,
§6.5.7p3, §6.5.7p4) are calls of functions that first test the operands
(`checks`). Where the test fails they divide by zero, which is undefined
in the lowered program too, and which the checked semantics
(`safecc.Compiler.cChecked`) ends with the trap status. So the compiler
with run-time checks covers arithmetic on wide integers as it does
arithmetic in a register.

A compound assignment (§6.5.16.2), a `switch` (§6.8.4.2) and an access to
a volatile object keep what they need in temporary objects of the
function. The other lowering (`safecc.Front.Wide.Trans`) has none, which
its proof needs; it passes the address of the left operand to a function
instead, which the check of the safe profile does not follow for every
left operand.

This pass is tested (the interpreter on the core program against the
executable of the lowered one), not proved.
-/

namespace safecc.Front.Wide.Checked

open safecc.C

/-- The functions with checks, in C, after `helpers`: `chk` has undefined
behaviour when its argument is zero (§6.5.5p5), and every other function
calls it with the condition under which the operation of the core
language is defined, then computes as the function without the check
does. `cnt` is the count of a shift given as a wide integer: 64, which
no shift allows, when it is not below `2^32`.

* `adds`, `subs` (§6.5p5): the result has the sign of the mathematical
  one, which is the case unless the operands of the sum have the same
  sign and the result the other, or those of the difference different
  signs and the result not that of the first.
* `muls` (§6.5p5): the product of the magnitudes, of which `mulw` gives
  the two words of a product of words, is at most `2^63 - 1`, or `2^63`
  when the signs differ.
* `negs` (§6.5p5): the operand is not `-2^63`.
* `divuc`, `remuc`, `divsc`, `remsc` (§6.5.5p5, §6.5.5p6): the divisor is
  not zero, and the operands are not `-2^63` and `-1`.
* `shlc`, `shrc`, `sarc` (§6.5.7p3): the count is below 64.
* `shls` (§6.5.7p4): also, the operand is not negative and has no bit
  that the shift would move into or past the sign bit. -/
def checks : List (String × String) := [
  ("chk", "static int __safecc_ll_chk(int ok) { return 1 / ok; }"),
  ("cnt", "static unsigned __safecc_ll_cnt(L n) { return n.hi ? 64u : n.lo; }"),
  ("mulw", "static L __safecc_ll_mulw(unsigned a, unsigned b) {\n\
     unsigned a0 = a & 0xffffu, a1 = a >> 16, b0 = b & 0xffffu, b1 = b >> 16;\n\
     unsigned p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;\n\
     unsigned mid = (p00 >> 16) + (p01 & 0xffffu) + (p10 & 0xffffu);\n\
     L r;\n\
     r.lo = (p00 & 0xffffu) | (mid << 16);\n\
     r.hi = p11 + (p01 >> 16) + (p10 >> 16) + (mid >> 16);\n\
     return r; }"),
  ("adds", "static L __safecc_ll_adds(L a, L b) { L r; r = __safecc_ll_add(a, b);\n\
     __safecc_ll_chk(!((~(a.hi ^ b.hi) & (a.hi ^ r.hi)) >> 31));\n\
     return r; }"),
  ("subs", "static L __safecc_ll_subs(L a, L b) { L r; r = __safecc_ll_sub(a, b);\n\
     __safecc_ll_chk(!(((a.hi ^ b.hi) & (a.hi ^ r.hi)) >> 31));\n\
     return r; }"),
  ("muls", "static L __safecc_ll_muls(L a, L b) {\n\
     unsigned na = a.hi >> 31, nb = b.hi >> 31; int ok; L x, y, c, p;\n\
     x = a; y = b;\n\
     if (na) x = __safecc_ll_neg(a);\n\
     if (nb) y = __safecc_ll_neg(b);\n\
     if (x.hi && y.hi) ok = 0;\n\
     else {\n\
       c = __safecc_ll_mulw(x.hi ? x.hi : y.hi, x.hi ? y.lo : x.lo);\n\
       p = __safecc_ll_mulw(x.lo, y.lo);\n\
       ok = c.hi == 0 && p.hi + c.lo >= p.hi;\n\
       p.hi = p.hi + c.lo;\n\
       if (na != nb) ok = ok && (p.hi < 0x80000000u || (p.hi == 0x80000000u && p.lo == 0));\n\
       else ok = ok && p.hi < 0x80000000u;\n\
     }\n\
     __safecc_ll_chk(ok);\n\
     return __safecc_ll_mul(a, b); }"),
  ("negs", "static L __safecc_ll_negs(L a) {\n\
     __safecc_ll_chk(!(a.hi == 0x80000000u && a.lo == 0));\n\
     return __safecc_ll_neg(a); }"),
  ("divuc", "static L __safecc_ll_divuc(L a, L b) {\n\
     __safecc_ll_chk((b.lo | b.hi) != 0);\n\
     return __safecc_ll_divu(a, b); }"),
  ("remuc", "static L __safecc_ll_remuc(L a, L b) {\n\
     __safecc_ll_chk((b.lo | b.hi) != 0);\n\
     return __safecc_ll_remu(a, b); }"),
  ("divsc", "static L __safecc_ll_divsc(L a, L b) {\n\
     __safecc_ll_chk((b.lo | b.hi) != 0);\n\
     __safecc_ll_chk(!(a.hi == 0x80000000u && a.lo == 0 && (b.lo & b.hi) == ~0u));\n\
     return __safecc_ll_divs(a, b); }"),
  ("remsc", "static L __safecc_ll_remsc(L a, L b) {\n\
     __safecc_ll_chk((b.lo | b.hi) != 0);\n\
     __safecc_ll_chk(!(a.hi == 0x80000000u && a.lo == 0 && (b.lo & b.hi) == ~0u));\n\
     return __safecc_ll_rems(a, b); }"),
  ("shlc", "static L __safecc_ll_shlc(L a, unsigned n) {\n\
     __safecc_ll_chk(n < 64);\n\
     return __safecc_ll_shl(a, n); }"),
  ("shrc", "static L __safecc_ll_shrc(L a, unsigned n) {\n\
     __safecc_ll_chk(n < 64);\n\
     return __safecc_ll_shr(a, n); }"),
  ("sarc", "static L __safecc_ll_sarc(L a, unsigned n) {\n\
     __safecc_ll_chk(n < 64);\n\
     return __safecc_ll_sar(a, n); }"),
  ("shls", "static L __safecc_ll_shls(L a, unsigned n) {\n\
     __safecc_ll_chk(n < 64);\n\
     __safecc_ll_chk(!(a.hi >> 31));\n\
     if (n) __safecc_ll_chk(!__safecc_ll_nz(__safecc_ll_shr(a, 63 - n)));\n\
     return __safecc_ll_shl(a, n); }")]

/-- All the functions: one only calls those before it. -/
def allHelpers : List (String × String) := helpers ++ checks

/-- Whether the text `s` contains `sub`. -/
def mentions (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- The helpers a set of helpers needs: those named, and those their
texts call, in the order of `allHelpers`. -/
def closure (used : List String) : List (String × String) :=
  -- a function only calls earlier ones: one pass from the last to the first
  (allHelpers.foldr (fun (h : String × String) (acc : List String × List (String × String)) =>
    if acc.1.contains h.1 then
      (acc.1 ++ (allHelpers.filter fun g => mentions h.2 (tag ++ "_" ++ g.1 ++ "(") && g.1 != h.1).map
        (·.1), h :: acc.2)
    else acc) (used, [])).2

/-- The program of the functions `used` and the structure they work on,
for the target `t`, elaborated as the safe profile takes it
(`Elab.nullGuard`). -/
def runtime (t : Target) (used : List String) : Except String Program := do
  let src := source (closure used)
  let p ← (Id.run (elabFile t (fun _ => (none : Option String)) "<64-bit integers>" src true (own := true))).mapError
    fun e => s!"the functions for 64-bit integers: {e}"
  -- the structure is aligned as the integer type is (`_Alignas` is not in
  -- the source language yet)
  return { p with
    composites := p.composites.map fun d =>
      if d.tag == tag then { d with align := t.dataModel.sizeOf .llong } else d,
    funs := p.funs.filter (·.name != "main") }

/-! ## The translation -/

/-- What the translation of a function collects: the helpers it calls and
the temporary objects it needs. -/
structure St where
  used : List String := []
  temps : List (Ident × CType) := []
  deriving Inhabited

abbrev M := StateT St (Except String)

section
variable (dm : DataModel)

/-- A call of the helper `name`. -/
def callH (name : String) (ret : CType) (ps : List CType) (args : List Expr) : M Expr := do
  modify fun s => if s.used.contains name then s else { s with used := name :: s.used }
  return .call (.function ret ps false) (.funcAddr (tag ++ "_" ++ name)) args

/-- A temporary object of the function. -/
def temp (t : CType) : M Ident := do
  let s ← get
  let x := s!".wide.{s.temps.length}"
  set { s with temps := s.temps ++ [(x, t)] }
  return x

/-- An lvalue for `l`, for which `simpleLv` holds, that designates the
object that `l` designates now, also after something is stored: the values
that `l` loads are kept in temporaries, by the assignments that are
returned to be evaluated first. `none` if `l` loads a pointer. -/
def holdLv : Expr → Option (M (List Expr × Expr))
  | .member e k t f => (holdLv e).map fun a => do let (as, e) ← a; return (as, .member e k t f)
  | .deref e => (holdLv e).map fun a => do let (as, e) ← a; return (as, .deref e)
  | .decay e => (holdLv e).map fun a => do let (as, e) ← a; return (as, .decay e)
  | .unop op k e => (holdLv e).map fun a => do let (as, e) ← a; return (as, .unop op k e)
  | .cast s t e => (holdLv e).map fun a => do let (as, e) ← a; return (as, .cast s t e)
  | .ptrAdd t e g => (holdLv e).bind fun a => (holdLv g).map fun b => do
    let (as, e) ← a
    let (bs, g) ← b
    return (as ++ bs, .ptrAdd t e g)
  | .binop op k e g => (holdLv e).bind fun a => (holdLv g).map fun b => do
    let (as, e) ← a
    let (bs, g) ← b
    return (as ++ bs, .binop op k e g)
  | .load (.int k) e => some do
    let t ← temp (.int k)
    return ([.assign (.int k) (.var t) (.load (.int k) e)], .load (.int k) (.var t))
  | .load .. => none
  | e => some (pure ([], e))

/-- The low word of a translated wide integer. -/
def lo (e : Expr) : M Expr := callH "lo" U [S] [e]

/-- A wide constant (§6.4.4.1). -/
def const (v : Int) : M Expr :=
  let n := (v % 2 ^ 64).toNat
  callH "mk" S [U, U] [.intConst .uint (n % 2 ^ 32 : Nat), .intConst .uint (n / 2 ^ 32 : Nat)]

/-- The translation `e'` of the scalar `e`, where a scalar is tested
against zero (§6.5.3.3p5, §6.5.13–§6.5.15, §6.8.4.1, §6.8.5). -/
def scalar (e e' : Expr) : M Expr :=
  if wideE dm e then callH "nz" I [S] [e'] else pure e'

/-- The translation `e'` of the integer `e`, as an integer that fits a
register: the count of a shift (§6.5.7) or the integer added to a pointer
(§6.5.6p8). For the values for which the operation is defined, this is
the same value. -/
def narrow (e e' : Expr) : M Expr := do
  if wideE dm e then return .cast U I (← lo e') else return e'

/-- The conversion from `src` to `dst` of the translated value `e'`
(§6.3.1.2, §6.3.1.3, §6.3.2.3p5–p6). -/
def cast (src dst : CType) (e' : Expr) : M Expr := do
  match src, dst with
  | _, .void => return .cast (ty dm src) .void e'
  | .int ks, .int kd =>
    if wide dm ks then
      if wide dm kd then return e'
      else if kd == .bool then return .cast I (.int .bool) (← callH "nz" I [S] [e'])
      else if kd == .uint then lo e'
      else return .cast U (.int kd) (← lo e')
    else if wide dm kd then
      if dm.isSigned ks then
        callH "sext" S [I] [if ks == .int then e' else .cast (.int ks) I e']
      else callH "zext" S [U] [if ks == .uint then e' else .cast (.int ks) U e']
    else return .cast src dst e'
  | .int ks, .pointer .. =>
    if wide dm ks then return .cast U (ty dm dst) (← lo e')
    else return .cast src (ty dm dst) e'
  | .pointer .., .int kd =>
    if wide dm kd then callH "zext" S [U] [.cast (ty dm src) U e']
    else return .cast (ty dm src) dst e'
  | _, _ => return .cast (ty dm src) (ty dm dst) e'

/-- The translation `e'` of the count `e` of a shift whose left operand
fits a register (§6.5.7p3): as `narrow`, but a wide count that is negative or not below the width stays one for which the shift is
undefined (`cnt`, and the conversion of a value from `2^31` on to `int`,
which is negative, §6.3.1.3p3). -/
def narrowCount (e e' : Expr) : M Expr := do
  if wideE dm e then return .cast U I (← callH "cnt" U [S] [e']) else return e'

/-- The count of a shift whose left operand is wide: an `unsigned`. A count
that is negative or not below 64 stays one (`cnt`; the
conversion of a negative value to `unsigned`, §6.3.1.3p2). -/
def count (e e' : Expr) : M Expr := do
  if wideE dm e then callH "cnt" U [S] [e']
  else match kindOf e with
    | some .uint => return e'
    | some k => return .cast (.int k) U e'
    | none => return e'

/-- A binary operator at the wide kind `k`, on translated operands; `e2`
is the right operand before translation. The operators that are undefined
on some operands are the functions of `checks`. -/
def binop (op : DataModel.ArithOp) (k : IntKind) (a b : Expr) (e2 : Expr) : M Expr := do
  let sg := dm.isSigned k
  match op with
  | .shl => callH (if sg then "shls" else "shlc") S [S, U] [a, ← count dm e2 b]
  | .shr =>
    callH (if sg then "sarc" else "shrc") S [S, U]
      [a, ← count dm e2 b]
  | .add => callH (if sg then "adds" else "add") S [S, S] [a, b]
  | .sub => callH (if sg then "subs" else "sub") S [S, S] [a, b]
  | .mul => callH (if sg then "muls" else "mul") S [S, S] [a, b]
  | .div =>
    callH (if sg then "divsc" else "divuc") S [S, S] [a, b]
  | .rem =>
    callH (if sg then "remsc" else "remuc") S [S, S] [a, b]
  | .band => callH "band" S [S, S] [a, b]
  | .bor => callH "bor" S [S, S] [a, b]
  | .bxor => callH "bxor" S [S, S] [a, b]

/-- A binary operator at any kind, on translated operands. -/
def arith (op : DataModel.ArithOp) (k : IntKind) (a b : Expr) (e2 : Expr) : M Expr := do
  if wide dm k then binop dm op k a b e2
  else if op.isShift then return .binop op k a (← narrowCount dm e2 b)
  else return .binop op k a b

/-- A comparison at the wide kind `k`, on translated operands. -/
def cmp (op : DataModel.CmpOp) (k : IntKind) (a b : Expr) : M Expr :=
  let sg := dm.isSigned k
  let name := match op with
    | .eq => "eq"
    | .ne => "ne"
    | .lt => if sg then "lts" else "ltu"
    | .le => if sg then "les" else "leu"
    | .gt => if sg then "gts" else "gtu"
    | .ge => if sg then "ges" else "geu"
  callH name I [S, S] [a, b]

mutual
/-- The translation of an expression. -/
def expr : Expr → M Expr
  | .intConst k v => if wide dm k then const v else pure (.intConst k v)
  | .nullPtr t => pure (.nullPtr (ty dm t))
  | .var x => pure (.var x)
  | .deref e => do return .deref (← expr e)
  | .member e k t f => do return .member (← expr e) k t f
  | .load t e => do return .load (ty dm t) (← expr e)
  | .addrOf e => do return .addrOf (← expr e)
  | .decay e => do return .decay (← expr e)
  | .funcAddr f => pure (.funcAddr f)
  | .unop op k e => do
    let e' ← expr e
    if wide dm k then
      let neg := if dm.isSigned k then "negs" else "neg"
      callH (match op with | .neg => neg | .bnot => "bnot") S [S] [e']
    else return .unop op k e'
  | .lnot e => do return .lnot (← scalar dm e (← expr e))
  | .binop op k e1 e2 => do
    let a ← expr e1
    let b ← expr e2
    arith dm op k a b e2
  | .cmp op k e1 e2 => do
    let a ← expr e1
    let b ← expr e2
    if wide dm k then cmp dm op k a b else return .cmp op k a b
  | .ptrCmp op e1 e2 => do
    let a ← expr e1
    let b ← expr e2
    return .ptrCmp op a b
  | .ptrAdd elem p n => do
    let p' ← expr p
    let n' ← expr n
    return .ptrAdd (ty dm elem) p' (← narrow dm n n')
  | .ptrDiff elem p q => do
    let p' ← expr p
    let q' ← expr q
    return .ptrDiff (ty dm elem) p' q'
  | .cast src dst e => do cast dm src dst (← expr e)
  | .logAnd e1 e2 => do
    let a ← scalar dm e1 (← expr e1)
    let b ← scalar dm e2 (← expr e2)
    return .logAnd a b
  | .logOr e1 e2 => do
    let a ← scalar dm e1 (← expr e1)
    let b ← scalar dm e2 (← expr e2)
    return .logOr a b
  | .cond c e1 e2 => do
    let c' ← scalar dm c (← expr c)
    let a ← expr e1
    let b ← expr e2
    return .cond c' a b
  | .assign t l r => do
    let l' ← expr l
    let r' ← expr r
    return .assign (ty dm t) l' r'
  | .assignOp lk op ck post l r => do
    let l' ← expr l
    let r' ← expr r
    if !wide dm lk && !wide dm ck then
      return .assignOp lk op ck post l' (← if op.isShift then narrowCount dm r r' else pure r')
    -- §6.5.16.2p3: the address once, then the right operand, the old
    -- value, the operation at `ck` and the store, as the core semantics
    -- orders them. A right operand that may change something is kept in a
    -- temporary, so that the object is read after it
    let T := ty dm (.int lk)
    let quiet := simpleLv r
    let (keep, rv) ← (if quiet then pure ([], r') else do
      let Tr := ty dm (.int ((kindOf r).getD ck))
      let t ← temp Tr
      pure ([.assign Tr (.var t) r'], .load Tr (.var t)) : M (List Expr × Expr))
    -- an lvalue whose evaluation changes nothing needs no pointer to its
    -- object: it is evaluated twice, with the values it loads kept if the
    -- right operand may change them
    let held : Option (M (List Expr × Expr)) :=
      if !simpleLv l' then none else if quiet then some (pure ([], l')) else holdLv l'
    let (addr, obj) ← held.getD do
      let pt : CType := .pointer {} T
      let p ← temp pt
      return ([.assign pt (.var p) (.addrOf l')], .deref (.load pt (.var p)))
    let new (old : Expr) : M Expr := do
      let a ← cast dm (.int lk) (.int ck) old
      cast dm (.int ck) (.int lk) (← arith dm op ck a rv r)
    let body ← (if post then do
      let o ← temp T
      let n ← new (.load T (.var o))
      pure (.comma (.assign T (.var o) (.load T obj)) (.comma (.assign T obj n) (.load T (.var o))))
    else do pure (.assign T obj (← new (.load T obj))) : M Expr)
    return (addr ++ keep).foldr .comma body
  | .ptrAssignAdd elem post l n => do
    let l' ← expr l
    let n' ← expr n
    return .ptrAssignAdd (ty dm elem) post l' (← narrow dm n n')
  | .vload t e => do
    let e' ← expr e
    if !wideT dm t then return .vload (ty dm t) e'
    -- §6.7.3p7, implementation-defined: an access to a volatile object of
    -- 64 bits is an access to each of its words, the low one first
    let pt : CType := .pointer {} S
    let p ← temp pt
    let word (m : String) : Expr := .vload U (.member (.deref (.load pt (.var p))) .struct tag m)
    return .comma (.assign pt (.var p) (.addrOf e')) (← callH "mk" S [U, U] [word "lo", word "hi"])
  | .vstore t l r => do
    let l' ← expr l
    let r' ← expr r
    if !wideT dm t then return .vstore (ty dm t) l' r'
    let pt : CType := .pointer {} S
    let p ← temp pt
    let v ← temp S
    let word (m : String) : Expr :=
      .vstore U (.member (.deref (.load pt (.var p))) .struct tag m)
        (.load U (.member (.var v) .struct tag m))
    return .comma (.assign pt (.var p) (.addrOf l')) (.comma (.assign S (.var v) r')
      (.comma (word "lo") (.comma (word "hi") (.load S (.var v)))))
  | .comma e1 e2 => do
    let a ← expr e1
    let b ← expr e2
    return .comma a b
  | .call fty f args => do
    let f' ← expr f
    let as ← exprs args
    return .call (ty dm fty) f' as
/-- The translations of the arguments of a call. -/
def exprs : List Expr → M (List Expr)
  | [] => pure []
  | e :: es => do
    let e' ← expr e
    return e' :: (← exprs es)
end

/-- The translation of a controlling expression. -/
def test (c : Expr) : M Expr := do scalar dm c (← expr dm c)

/-- The translation of a statement. -/
def stmt : Stmt → M Stmt
  | .skip => pure .skip
  | .expr e => do return .expr (← expr dm e)
  | .seq a b => do
    let a' ← stmt a
    let b' ← stmt b
    return .seq a' b'
  | .ite c a b => do
    let c' ← test dm c
    let a' ← stmt a
    let b' ← stmt b
    return .ite c' a' b'
  | .while c b => do
    let c' ← test dm c
    return .while c' (← stmt b)
  | .doWhile b c => do
    let b' ← stmt b
    return .doWhile b' (← test dm c)
  | .for c s b => do
    let c' ← match c with
      | some c => some <$> test dm c
      | none => pure none
    let s' ← match s with
      | some s => some <$> expr dm s
      | none => pure none
    return .for c' s' (← stmt b)
  | .break => pure .break
  | .continue => pure .continue
  | .return e => do
    match e with
    | some e => return .return (some (← expr dm e))
    | none => return .return none
  | .block ds b => do return .block (ds.map fun d => (d.1, ty dm d.2)) (← stmt b)
  | .labeled l s => do return .labeled l (← stmt s)
  | .switch k e b => do
    let e' ← expr dm e
    let b' ← stmt b
    if !wide dm k then return .switch k e' b'
    -- §6.8.4.2: the value once, then the number of the label whose
    -- constant it equals, or 0, which is no label
    let cs := b.caseLabels
    let t ← temp S
    let mut sel : Expr := .intConst .int 0
    for (c, i) in (cs.zip (List.range cs.length)).reverse do
      let eq ← callH "eq" I [S, S] [.load S (.var t), ← const c]
      sel := .cond eq (.intConst .int (i + 1 : Nat)) sel
    return .switch .int (.comma (.assign S (.var t) e') sel) (relabel cs b')
  | .goto l => pure (.goto l)
  | .uninit x t => pure (.uninit x (ty dm t))

/-- The translation of a function definition: its temporaries are objects
of its outermost block. -/
def fn (f : FunDef) : M FunDef := do
  modify fun s => { s with temps := [] }
  let body ← stmt dm f.body
  let temps := (← get).temps
  let body := match body with
    | .block ds b => .block (ds ++ temps) b
    | b => if temps.isEmpty then b else .block temps b
  return { f with ret := ty dm f.ret, params := f.params.map fun p => (p.1, ty dm p.2), body }

end

/-- The program without integers wider than a register, for the target `t`
with registers of 32 bits, with run-time checks. -/
def lower (t : Target) (prog : Program) : Except String Program := do
  let dm := t.dataModel
  let (funs, st) ← (prog.funs.mapM (fn dm)).run {}
  let rt ← runtime t st.used
  return { prog with
    composites := rt.composites ++ prog.composites.map (defn dm),
    globals := prog.globals.map (global dm),
    funs := rt.funs ++ funs }

end safecc.Front.Wide.Checked
