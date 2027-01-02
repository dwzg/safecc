-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabStmt
import safecc.Front.Sem.ElabEff
import safecc.Front.Sem.Order
import safecc.Front.Sem.ElabPtr
import safecc.Front.Sem.ElabBit
import safecc.Front.Sem.ElabPAssign
import safecc.Front.Sem.ElabPEff
import safecc.Front.Sem.ElabIce
import safecc.Front.Sem.ElabPStmt
import safecc.Front.Sem.ElabLStmt
import safecc.Front.Sem.ElabTag
import safecc.Front.Sem.Fun
import safecc.Front.Parse
import safecc.Front.Elab.Link

/-!
# The surface semantics of integer expressions and assignments

`safecc.Front.Sem.val` and `ty`, and `exec` and `tyA`, on expressions
whose values C17 fixes, on the LP64 data model. `elab_int` and
`elab_assign` prove that the elaborator gives, for each of them, a core
expression with the same value (and memory) or the same undefined
behaviour.
-/

namespace SemTests

open safecc safecc.C safecc.Front safecc.Front.Sem

def dm : DataModel := DataModel.lp64

/-- One enumeration constant, `RED = 2`, and nothing else in scope. -/
def σ0 : Denv := fun x => if x == "RED" then some (.enumC 2) else none

def c (v : Nat) (k : IntKind := .int) : Ast.Expr := .const (.int v k)
def neg (e : Ast.Expr) : Ast.Expr := .unary "-" e
def bin (op : Ast.BinOp) (a b : Ast.Expr) : Ast.Expr := .binary op a b

def tyOf (e : Ast.Expr) : Option IntKind := ty dm σ0 e
def valOf (e : Ast.Expr) : Except UB Int := val dm σ0 (Mem.empty 64) e

-- §6.3.1.8p1: `-1` converted to `unsigned int` is `UINT_MAX`
#guard tyOf (bin .lt (neg (c 1)) (c 0 .uint)) == some .int
#guard valOf (bin .lt (neg (c 1)) (c 0 .uint)) matches .ok 0
-- and to `long` it stays `-1`
#guard valOf (bin .lt (neg (c 1)) (c 0 .long)) matches .ok 1
-- §6.5.3.3p4
#guard tyOf (.unary "~" (c 0 .uint)) == some .uint
#guard valOf (.unary "~" (c 0 .uint)) matches .ok 4294967295
-- §6.5.3.3p5
#guard valOf (.unary "!" (c 5)) matches .ok 0
-- §6.5.5p5, p6: division by zero; the quotient truncated toward zero
#guard valOf (bin .div (c 1) (c 0)) matches .error .divByZero
#guard valOf (bin .rem (neg (c 7)) (c 2)) matches .ok (-1)
-- §6.5p5: a signed result that is not representable
#guard valOf (bin .add (c 2147483647) (c 1)) matches .error .signedOverflow
-- §6.5.7p3, p4: the shift count, and a result that is not representable
#guard valOf (bin .shl (c 1) (c 32)) matches .error .shiftCount
#guard valOf (bin .shl (c 1) (c 31)) matches .error .shiftOverflow
-- §6.5.13p4, §6.5.14p4: the second operand is not evaluated
#guard valOf (bin .land (c 0) (bin .div (c 1) (c 0))) matches .ok 0
#guard valOf (bin .lor (c 1) (bin .div (c 1) (c 0))) matches .ok 1
-- §6.5.15p5: the usual arithmetic conversions on the second and third operands
#guard tyOf (.cond (c 1) (c 2) (c 3 .uint)) == some .uint
#guard valOf (.cond (c 1) (c 2) (c 3 .uint)) matches .ok 2
-- §6.5.17p2: the type and value of the right operand
#guard tyOf (.comma (c 1) (c 2 .uint)) == some .uint
-- §6.4.4.3p2: an enumeration constant has type `int`; §6.3.1.1p2
#guard tyOf (bin .add (.ident "RED") (c 1 .uchar)) == some .int
#guard valOf (bin .add (.ident "RED") (c 1 .uchar)) matches .ok 3
-- outside the fragment: a constant without its type, an undeclared name
#guard tyOf (c 2147483648) == none
#guard tyOf (.ident "nope") == none

/-- The theorem applies to the expressions above: on LP64, an expression
without identifiers needs no more than the data model. -/
example (n : Nat) (e : Ast.Expr) (k : IntKind) (s : Elab.St) (ctx : Ctx Stmt) (env : C.Env)
    (hd : s.dm = dm) (hc : ctx.dm = dm) (ht : ty dm (fun _ => none) e = some k)
    {v0 v : Elab.EV} {s1 s' : Elab.St}
    (he : Elab.elabExpr n e s = .ok (v0, s1)) (hr : Elab.rval v0 s1 = .ok (v, s')) :
    v.t = .int k ∧ ∃ N, ∀ f, N ≤ f → ∀ m,
      Interp.evalRv ctx env f v.e m = coreRes k m (val dm (fun _ => none) m e) := by
  obtain ⟨h1, -, -, -, -, -, N, hN⟩ := elab_int sane_lp64 hc e n (Agrees.closed hd) ht he hr
  exact ⟨h1, N, fun f hf m => hN f hf m (Plain.of (fun _ _ _ h => by cases h) m)⟩

/-! ## Assignments -/

/-- One `int` object holding 5, at the address `alloc` gives it. -/
def obj : Mem × Pointer :=
  match (Mem.empty 64).alloc .object 4 4 false (Mem.encodeInt 4 5) with
  | some (m, id) => (m, ⟨.alloc id, (m.allocs.getD id default).base⟩)
  | none => (Mem.empty 64, Pointer.null)

/-- `x`, the object above, and `RED`. -/
def σ1 : Denv := fun y =>
  if y == "x" then some (.obj .int obj.2) else σ0 y

def x : Ast.Expr := .ident "x"

/-- The value of an assignment, and the value of `x` after it. -/
def execOf (e : Ast.Expr) : Except UB (Int × Int) := do
  let (v, m) ← exec dm σ1 obj.1 e
  let after ← readInt dm m .int obj.2
  return (v, after)

#guard tyA dm σ1 (.assign "+=" x (c 3)) == some .int
-- §6.5.16.2p3
#guard execOf (.assign "+=" x (c 3)) matches .ok (8, 8)
-- §6.5.16.1p2: the value converted to the type of the object (§6.3.1.3p3)
#guard execOf (.assign "=" x (c 4294967295 .uint)) matches .ok (-1, -1)
-- §6.5.2.4p2: the value is the old one; §6.5.3.1p2
#guard execOf (.postfix false x) matches .ok (5, 6)
#guard execOf (.prefix true x) matches .ok (4, 4)
-- §6.5.7p3: the count is at least the width of the promoted left operand
#guard execOf (.assign "<<=" x (c 40)) matches .error .shiftCount
-- §6.5.16.2p3 with §6.3.1.8: `x /= 2u` divides 5u by 2u
#guard execOf (.assign "/=" x (c 2 .uint)) matches .ok (2, 2)
-- the right operand reads the object too
#guard execOf (.assign "=" x (bin .mul x x)) matches .ok (25, 25)
-- outside the fragment: an enumeration constant is not an object
#guard tyA dm σ1 (.assign "=" (.ident "RED") (c 1)) == none

/-! ## Statements -/

/-- `x -= 1;` -/
def dec : Ast.Stmt := .expr (some (.assign "-=" x (c 1)))

/-- `while (x > 3) x -= 1;` -/
def loop : Ast.Stmt := .while (bin .gt x (c 3)) dec

#guard stmtOk dm σ1 loop
#guard stmtOk dm σ1 (.compound [.stmt 1 (.ifElse x .break .continue), .stmt 2 (.expr none)])
-- outside the fragment: `return`, and a declaration
#guard !stmtOk dm σ1 (.return none)
#guard !stmtOk dm σ1 (.while (.ident "nope") dec)

/-- The memory after `x -= 1` from the memory `m`, or the empty one. -/
def after (m : Mem) : Mem := ((eff dm σ1 m (.assign "-=" x (c 1))).toOption).getD m

-- §6.8.5.1p1: the loop runs its body twice, from 5 down to 3
#guard readInt dm (after (after obj.1)) .int obj.2 matches .ok 3
example : Exec (eff dm σ1) (cval dm σ1) obj.1 loop (.ok .normal (after (after obj.1))) :=
  .whileNext (x := 1) (m' := after obj.1) rfl (by decide) (.expr rfl) (by decide) <|
  .whileNext (x := 1) rfl (by decide) (.expr rfl) (by decide) <|
  .whileF rfl

-- §6.8.6.3p2: `break` ends the loop at once; a block passes it on (§6.8p3)
example : Exec (eff dm σ1) (cval dm σ1) obj.1 (.while x (.compound [.stmt 1 .break, .stmt 2 dec]))
    (.ok .normal obj.1) :=
  .whileBrk (x := 5) rfl (by decide) (.block (.stop .brk (by intro _ h; cases h)))

/-- `do x -= 1; while (x > 3);` -/
def doLoop : Ast.Stmt := .doWhile dec (bin .gt x (c 3))

/-- `for (x = 4; x; x -= 1) ;` -/
def forLoop : Ast.Stmt := .for (some (.assign "=" x (c 4))) (some x) (some (.assign "-=" x (c 1)))
  (.expr none)

#guard stmtOk dm σ1 doLoop
#guard stmtOk dm σ1 forLoop
-- §6.8.5.3p2: both clauses may be omitted
#guard stmtOk dm σ1 (.for none none none .break)

-- §6.8.5.2p1: the body runs before the test, twice from 5
example : Exec (eff dm σ1) (cval dm σ1) obj.1 doLoop (.ok .normal (after (after obj.1))) :=
  .doNext (.expr rfl) (by decide) (x := 1) rfl (by decide) <|
  .doF (.expr rfl) (by decide) rfl

-- §6.8.5.3p2: an omitted condition is a nonzero constant; `break` ends the loop
example : Exec (eff dm σ1) (cval dm σ1) obj.1 (.for none none none .break) (.ok .normal obj.1) :=
  .forBrk (x := 1) rfl (by decide) .brk

/-- `while (x-- > 3) ;` -/
def postLoop : Ast.Stmt := .while (bin .gt (.postfix true x) (c 3)) (.expr none)

/-- The memory after `x--` from the memory `m`, or `m`. -/
def dec1 (m : Mem) : Mem := ((eff dm σ1 m (.postfix true x)).toOption).getD m

#guard stmtOk dm σ1 postLoop
-- §6.5.2.4p2 in a controlling expression: the test reads 5, 4 and 3,
-- and each test decrements, so the loop ends with `x` at 2
#guard readInt dm (dec1 (dec1 (dec1 obj.1))) .int obj.2 matches .ok 2
example : Exec (eff dm σ1) (cval dm σ1) obj.1 postLoop (.ok .normal (dec1 (dec1 (dec1 obj.1)))) :=
  .whileNext (x := 1) (m1 := dec1 obj.1) rfl (by decide) .null (by decide) <|
  .whileNext (x := 1) (m1 := dec1 (dec1 obj.1)) rfl (by decide) .null (by decide) <|
  .whileF rfl

-- §6.5p2: a controlling expression with unsequenced accesses to `x`
example : Exec (eff dm σ1) (cval dm σ1) obj.1 (.ifThen (bin .add (.assign "=" x (c 1)) x) dec) .unseq :=
  .ifThenErr (x := .unseq) rfl

/-- The statement theorem applies to the fragment: every result of
`loop` other than unsequenced accesses, the elaborator's core statement
gives; and where the core statement does not run out of fuel, `loop`
has a result that is the core's or unsequenced accesses. -/
example (n : Nat) (s s' : Elab.St) (ctx : Ctx Stmt) (env : C.Env) (cs : Stmt)
    (ha : Agrees dm σ1 s ctx env) (hc : ctx.dm = dm)
    (he : Elab.elabStmt n loop s = .ok (cs, s')) (m : Mem) (r : SRes)
    (hr : Exec (eff dm σ1) (cval dm σ1) m loop r) (hu : r ≠ .unseq) :
    ∃ f, Interp.execStmt ctx env f cs none m = coreOut r :=
  (elab_stmt sane_lp64 hc (by decide) ha he).1 m r
    (Plain.of (fun y k p h => by
      simp only [σ1, σ0] at h
      split at h
      · cases h; rfl
      · split at h <;> cases h) m) hr hu

/-! ### Objects of character type -/

/-- An `unsigned char` object holding 200, in the memory of `x`. -/
def chr : Mem × Pointer :=
  match obj.1.alloc .object 1 1 false (Mem.encodeInt 1 200) with
  | some (m, id) => (m, ⟨.alloc id, (m.allocs.getD id default).base⟩)
  | none => (Mem.empty 64, Pointer.null)

/-- `x`, `RED` and `ch`, the object above. -/
def σch : Denv := fun y => if y == "ch" then some (.obj .uchar chr.2) else σ1 y

def chrE : Ast.Expr := .ident "ch"

/-- `while (ch > 198) { ch = ch - 1; x += ch; }` -/
def chrLoop : Ast.Stmt := .while (bin .gt chrE (c 198))
  (.compound [.stmt 1 (.expr (some (.assign "=" chrE (bin .sub chrE (c 1))))),
    .stmt 2 (.expr (some (.assign "+=" x chrE)))])

#guard stmtOk dm σch chrLoop

/-- The memory above satisfies the condition of the theorems: `ch` holds a
number. -/
example : Plain dm σch chr.1 := by
  intro y k p h hk bs hb
  simp only [σch, σ1, σ0] at h
  split at h
  · cases h
    have e : chr.1.loadBytes chr.2 1 1 = .ok (Mem.encodeInt 1 200) := by rfl
    rw [show dm.sizeOf .uchar = 1 from rfl, e] at hb
    cases hb; exact Mem.byteTag_encodeInt ..
  · split at h
    · cases h; cases hk
    · split at h <;> cases h

/-- The statement theorem applies to a program with an object of character
type, in every memory in which it holds a number; and it still holds one
afterwards. -/
example (n : Nat) (s s' : Elab.St) (ctx : Ctx Stmt) (env : C.Env) (cs : Stmt)
    (ha : Agrees dm σch s ctx env) (hc : ctx.dm = dm)
    (he : Elab.elabStmt n chrLoop s = .ok (cs, s')) (m m' : Mem) (hm : Plain dm σch m)
    (hr : Exec (eff dm σch) (cval dm σch) m chrLoop (.ok .normal m')) :
    (∃ f, Interp.execStmt ctx env f cs none m = .ok (.normal, m')) ∧ Plain dm σch m' :=
  ⟨(elab_stmt sane_lp64 hc (by decide) ha he).1 m _ hm hr (by intro h; cases h), hr.plain hm rfl⟩

/-! ## Side effects in operands -/

/-- How `run` ends from `obj`: the value and `x` after it, or `unseq`
or another undefined behaviour. -/
def runOf (e : Ast.Expr) : String :=
  match run dm σ1 obj.1 e with
  | .ok (v, m, _) =>
    match readInt dm m .int obj.2 with
    | .ok y => s!"{v} {y}"
    | .error _ => "?"
  | .error .unseq => "unseq"
  | .error .room => "room"
  | .error .clobbered => "clobbered"
  | .error (.ub _) => "ub"

-- §6.5p2: a side effect unsequenced with a value computation of the object
#guard runOf (bin .add (.assign "=" x (c 1)) x) == "unseq"
#guard runOf (bin .add (.postfix false x) x) == "unseq"
-- and with another side effect on it
#guard runOf (bin .mul (.prefix false x) (.prefix true x)) == "unseq"
-- §6.5.16p3: the update is sequenced after the value computation of the right operand
#guard runOf (.assign "=" x (bin .add x (c 1))) == "6 6"
#guard runOf (.assign "=" x (.postfix false x)) == "unseq"
-- §6.5.17p2: the comma's sequence point orders `x = 1` before the outer update
#guard runOf (.assign "=" x (.comma (.assign "=" x (c 1)) (c 2))) == "2 2"
-- §6.5.16.2p3: the left operand's value computation reads `x`
#guard runOf (.assign "+=" x (.comma (.assign "=" x (c 1)) (c 2))) == "unseq"
-- §6.5.13p4: a sequence point after the first operand of `&&`
#guard runOf (bin .land (.postfix false x) x) == "1 6"
-- §6.5.15p4: only the selected operand is evaluated
#guard runOf (bin .add (.cond (c 0) (.postfix false x) (c 7)) x) == "12 5"
#guard runOf (bin .mul (.prefix false x) (c 2)) == "12 6"
-- §6.5.5p5 in an operand after a side effect
#guard runOf (bin .div (.prefix false x) (c 0)) == "ub"

/-! ## Every order of evaluation -/

/-- `runOf`, with every unsequenced operand pair evaluated right to left. -/
def runRL (e : Ast.Expr) : String :=
  match runO dm σ1 (fun _ => true) obj.1 e with
  | .ok (v, m, _) =>
    match readInt dm m .int obj.2 with
    | .ok y => s!"{v} {y}"
    | .error _ => "?"
  | .error .unseq => "unseq"
  | .error .room => "room"
  | .error .clobbered => "clobbered"
  | .error (.ub _) => "ub"

/-- Expressions on which the orders are compared. -/
def orderCases : List Ast.Expr :=
  [bin .add (.assign "=" x (c 1)) x, bin .add x (.assign "=" x (c 1)),
   bin .mul (.prefix false x) (c 2), bin .sub (c 10) (.postfix true x),
   .assign "+=" x (c 3), .assign "+=" x (.comma (.assign "=" x (c 1)) (c 2)),
   bin .land (.postfix false x) x, bin .add (.cond (c 0) (.postfix false x) (c 7)) x,
   bin .div (.prefix false x) (c 0), bin .add (.comma (.assign "=" x (c 1)) (c 2)) (c 3)]

-- §6.5p3: right to left gives what left to right gives (`run_order`)
#guard orderCases.all fun e => runRL e == runOf e
-- with unsequenced accesses, in both orders: `x` read before or after `x = 1`
#guard runRL (bin .add x (.assign "=" x (c 1))) == "unseq"
#guard runRL (bin .sub (c 10) (.postfix true x)) == "5 4"

/-- The theorem applies: where `run` gives a value, so does every order. -/
example (m : Mem) (hw : m.WF) (hs : Sep dm σ1) (e : Ast.Expr) (o : Oracle) (v : Int) (m' : Mem)
    (f : Foot) (h : run dm σ1 m e = .ok (v, m', f)) : runO dm σ1 o m e = .ok (v, m', f) :=
  (run_order hs hw e o).1 h

/-- The theorem applies: on LP64, the elaborator's core expression for
an expression of the fragment evaluates as `run` says. -/
example (n : Nat) (e : Ast.Expr) (k : IntKind) (s : Elab.St) (ctx : Ctx Stmt) (env : C.Env)
    (ha : Agrees dm σ1 s ctx env) (hc : ctx.dm = dm) (ht : tyE dm σ1 e = some k)
    {v0 v : Elab.EV} {s1 s' : Elab.St}
    (he : Elab.elabExpr n e s = .ok (v0, s1)) (hr : Elab.rval v0 s1 = .ok (v, s')) :
    v.t = .int k ∧ EvE (Plain dm σ1) ctx env v.e k (fun m => run dm σ1 m e) := by
  obtain ⟨h1, -, -, -, -, -, h7⟩ := elab_eff sane_lp64 hc e n ha ht he hr
  exact ⟨h1, h7⟩

/-! ## Pointers and arrays -/

/-- `int a[3] = {10, 20, 30};` and `int *p = &a[1];`, at the addresses
`alloc` gives them. -/
def arr : Mem × Pointer × Pointer :=
  let bs := Mem.encodeInt 4 10 ++ Mem.encodeInt 4 20 ++ Mem.encodeInt 4 30
  match (Mem.empty 64).alloc .object 12 4 false bs with
  | some (m, id) =>
    let pa : Pointer := ⟨.alloc id, (m.allocs.getD id default).base⟩
    match m.alloc .object 8 8 false (Mem.encodePtr 8 { pa with addr := pa.addr + 4 }) with
    | some (m', id') => (m', pa, ⟨.alloc id', (m'.allocs.getD id' default).base⟩)
    | none => (m, pa, Pointer.null)
  | none => (Mem.empty 64, Pointer.null, Pointer.null)

/-- `struct S { int x; int *q; int y[2]; }` and
`union U { int i; unsigned char b; }`, laid out as on LP64. -/
def tagsS : TypeEnv :=
  let s : CompositeDef := { kind := .struct, tag := "S", members :=
    [⟨"x", .int .int⟩, ⟨"q", .pointer {} (.int .int)⟩, ⟨"y", .array (.int .int) 2⟩] }
  let u : CompositeDef := { kind := .union, tag := "U", members :=
    [⟨"i", .int .int⟩, ⟨"b", .int .uchar⟩] }
  (((TypeEnv.define dm [] s).bind (TypeEnv.define dm · u))).getD []

-- §6.7.2.1p15: the members in order, each aligned (the psABI's layout)
#guard memberOffset? tagsS .struct "S" "q" == some (8, .pointer {} (.int .int))
#guard memberOffset? tagsS .struct "S" "y" == some (16, .array (.int .int) 2)
-- §6.7.2.1p16: every member of a union at offset 0
#guard memberOffset? tagsS .union "U" "b" == some (0, .int .uchar)

/-- `struct S s = {5, &a[2], {7, 8}};`, `struct S *ps = &s;`,
`union U u = {0x0102};` and `union U v = {0x0304};` after the array and
the pointer. -/
def sm : Mem × Pointer × Pointer × Pointer × Pointer :=
  let pa := arr.2.1
  let bs := Mem.encodeInt 4 5 ++ Mem.encodeInt 4 0 ++ Mem.encodePtr 8 { pa with addr := pa.addr + 8 }
    ++ Mem.encodeInt 4 7 ++ Mem.encodeInt 4 8
  match arr.1.alloc .object 24 8 false bs with
  | some (m, id) =>
    let ps : Pointer := ⟨.alloc id, (m.allocs.getD id default).base⟩
    match m.alloc .object 8 8 false (Mem.encodePtr 8 ps) with
    | some (m, id') =>
      let pps : Pointer := ⟨.alloc id', (m.allocs.getD id' default).base⟩
      match m.alloc .object 4 4 false (Mem.encodeInt 4 0x0102) with
      | some (m, id'') =>
        let pu : Pointer := ⟨.alloc id'', (m.allocs.getD id'' default).base⟩
        match m.alloc .object 4 4 false (Mem.encodeInt 4 0x0304) with
        | some (m, i) => (m, ps, pps, pu, ⟨.alloc i, (m.allocs.getD i default).base⟩)
        | none => (m, ps, pps, pu, Pointer.null)
      | none => (m, ps, pps, Pointer.null, Pointer.null)
    | none => (m, ps, Pointer.null, Pointer.null, Pointer.null)
  | none => (arr.1, Pointer.null, Pointer.null, Pointer.null, Pointer.null)

def σp : PEnv where
  ids y :=
    if y == "a" then some (.obj (.array (.int .int) 3) {} arr.2.1)
    else if y == "p" then some (.obj (.pointer {} (.int .int)) {} arr.2.2)
    else if y == "s" then some (.obj (.composite .struct "S") {} sm.2.1)
    else if y == "ps" then some (.obj (.pointer {} (.composite .struct "S")) {} sm.2.2.1)
    else if y == "u" then some (.obj (.composite .union "U") {} sm.2.2.2.1)
    else if y == "v" then some (.obj (.composite .union "U") {} sm.2.2.2.2)
    else none
  tags := tagsS
  cq k tag f := { const := k == .struct && tag == "S" && f == "x" }

def a : Ast.Expr := .ident "a"
def p : Ast.Expr := .ident "p"
def idx (e i : Ast.Expr) : Ast.Expr := .index e i
def deref (e : Ast.Expr) : Ast.Expr := .unary "*" e
def addr (e : Ast.Expr) : Ast.Expr := .unary "&" e

/-- The value of an expression of the fragment, as an integer. -/
def pvalOf (e : Ast.Expr) : Except UB Int := do
  match ← pval dm σp sm.1 e with
  | .int x | .byte x _ => return x
  | .ptr q => return q.addr
  | .agg bs => return bs.length
  | .flt _ b => return b

def pbase : Int := arr.2.1.addr

-- §6.5.2.1p2: `E1[E2]` is `*((E1)+(E2))`; §6.3.2.1p3: `a` is `&a[0]`
#guard pvalOf (idx a (c 1)) matches .ok 20
#guard pvalOf (deref (bin .add a (c 2))) matches .ok 30
-- §6.5.3.2p4: `*p` is the object `p` points to; `p[1]` the next one
#guard pvalOf (deref p) matches .ok 20
#guard pvalOf (idx p (c 1)) matches .ok 30
#guard pvalOf (idx p (neg (c 1))) matches .ok 10
-- the integer may come first (§6.5.2.1p2, §6.5.6p8)
#guard pvalOf (idx (c 2) a) matches .ok 30
-- §6.5.6p9: the difference of the subscripts, in `ptrdiff_t`
#guard pty dm σp (bin .sub p a) matches some (.rv (.int .long))
#guard pvalOf (bin .sub p a) matches .ok 1
#guard pvalOf (bin .sub a p) matches .ok (-1)
-- §6.5.8p5 and §6.5.9p6
#guard pvalOf (bin .eq p (bin .add a (c 1))) matches .ok 1
#guard pvalOf (bin .lt p a) matches .ok 0
#guard pvalOf (bin .ge p (addr (idx a (c 0)))) matches .ok 1
-- §6.5.6p8: one past the last element is a pointer, but not an object
#guard (pvalOf (addr (idx a (c 3)))).toOption == some (pbase + 12)
#guard pvalOf (idx a (c 3)) matches .error _
#guard pvalOf (bin .add a (c 4)) matches .error .outOfBounds
#guard pvalOf (bin .sub p (c 2)) matches .error .outOfBounds
-- §6.5.3.2p3: `&*p` is `p`, and `*&a[2]` the object `a[2]`
#guard (pvalOf (addr (deref p))).toOption == some (pbase + 4)
#guard pvalOf (deref (addr (idx a (c 2)))) matches .ok 30
-- integer operators on the values the objects hold
#guard pvalOf (bin .mul (idx a (c 0)) (deref p)) matches .ok 200
#guard pvalOf (neg (idx p (c 1))) matches .ok (-30)
-- outside the fragment: the sum of two pointers (§6.5.6p2), and `&` of a value
#guard pty dm σp (bin .add a p) matches none
#guard pty dm σp (addr (c 1)) matches none

def mem (e : Ast.Expr) (f : String) : Ast.Expr := .member e false f
def arw (e : Ast.Expr) (f : String) : Ast.Expr := .member e true f
def s' : Ast.Expr := .ident "s"
def ps : Ast.Expr := .ident "ps"
def u : Ast.Expr := .ident "u"

-- §6.5.2.3p3: `s.x` designates the member, an lvalue; `x` is declared
-- `const`, so the lvalue is `const`-qualified
#guard pty dm σp (mem s' "x") matches some (.lv (.int .int) ⟨true, false⟩)
#guard pvalOf (mem s' "x") matches .ok 5
#guard (pvalOf (addr (mem s' "q"))).toOption == some (sm.2.1.addr + 8)
#guard pvalOf (deref (mem s' "q")) matches .ok 30
#guard pvalOf (idx (mem s' "y") (c 1)) matches .ok 8
#guard pvalOf (bin .sub (addr (idx (mem s' "y") (c 1))) (mem s' "y")) matches .ok 1
-- §6.5.2.3p4: `ps->y` is `(*ps).y`
#guard pvalOf (arw ps "x") matches .ok 5
#guard pvalOf (idx (arw ps "y") (c 0)) matches .ok 7
#guard pvalOf (mem (deref ps) "y" |> (idx · (c 1))) matches .ok 8
#guard pvalOf (arw (addr s') "q" |> deref) matches .ok 30
-- §6.5.2.3p6 and §6.2.6.1p7: the members of a union overlap; the byte at
-- the lowest address of `0x0102` is `2` on a little-endian machine
#guard pvalOf (mem u "i") matches .ok 0x0102
#guard pvalOf (mem u "b") matches .ok 2
-- a structure value is its bytes (§6.2.6.1p4)
#guard pvalOf s' matches .ok 24
-- outside the fragment: no such member, `.` on a pointer, `->` on a structure
#guard pty dm σp (mem s' "z") matches none
#guard pty dm σp (mem ps "x") matches none
#guard pty dm σp (arw s' "x") matches none

/-- The theorem applies: on LP64, without the checks of the safe profile,
the elaborator's core expression for an expression of the fragment
evaluates, where the surface semantics gives a value, to that value. -/
example (n : Nat) (e : Ast.Expr) (cl : Cl) (s : Elab.St) (ctx : Ctx Stmt) (env : C.Env)
    (ha : PAgrees dm σp s ctx env) (hc : ctx.dm = dm) (ht : pty dm σp e = some cl)
    {v0 v : Elab.EV} {s1 s' : Elab.St}
    (he : Elab.elabExpr n e s = .ok (v0, s1)) (hr : Elab.rval v0 s1 = .ok (v, s')) :
    v.t = cl.vt ∧ REv dm ctx env v.e cl.vt (fun m => pval dm σp m e) := by
  obtain ⟨-, -, -, h4, h5⟩ := (elab_ptr psane_lp64 hc e n ha ht he).rval psane_lp64 hc ha ht hr
  exact ⟨h4, h5⟩

/-! ## Assignment through an lvalue -/

def asn (l r : Ast.Expr) : Ast.Expr := .assign "=" l r

/-- The value of `l = r` as an integer, and then the value of `e` in the
memory after it. -/
def asgThen (l r e : Ast.Expr) : Except UB (Int × Int) := do
  let (w, m') ← asg dm σp sm.1 (asn l r)
  let x := match w with
    | .int x | .byte x _ => x
    | .ptr q => q.addr
    | .agg bs => bs.length
    | .flt _ b => b
  match ← pval dm σp m' e with
  | .int y | .byte y _ => return (x, y)
  | .ptr q => return (x, q.addr)
  | .agg bs => return (x, bs.length)
  | .flt _ b => return (x, b)

-- §6.5.16.1p2: the value is stored in the object `*p` designates, `a[1]`
#guard asgThen (deref p) (c 7) (idx a (c 1)) matches .ok (7, 7)
-- §6.5.16.1p2, §6.3.1.3p2: converted to `unsigned char`; §6.5.16p3: the
-- value of the expression is the value the object then has
#guard asgThen (mem u "b") (c 0x1ff) (mem u "i") matches .ok (0xff, 0x01ff)
#guard asgThen (arw ps "y" |> (idx · (c 1))) (bin .add (c 300) (mem s' "x")) (idx (mem s' "y") (c 1))
  matches .ok (305, 305)
-- a pointer is assigned a pointer of its type
#guard asgThen (arw ps "q") (addr (idx a (c 0))) (deref (mem s' "q")) matches .ok (_, 10)
#guard asgThen p a (deref p) matches .ok (_, 10)
-- §6.5.6p8: no object one past the end
#guard asgThen (idx a (c 3)) (c 1) (c 0) matches .error _
-- outside the fragment (§6.5.16p2, §6.5.16.1p1): a `const` member, an
-- array, an integer assigned to a pointer, pointers to different types
#guard asgTy dm σp (asn (mem s' "x") (c 1)) matches none
#guard asgTy dm σp (asn a p) matches none
#guard asgTy dm σp (asn p (c 1)) matches none
#guard asgTy dm σp (asn p (addr (mem u "b"))) matches none
#guard asgTy dm σp (asn (mem s' "y" |> (idx · (c 0))) (deref p)) matches some (.int .int)

def casn (op : String) (l r : Ast.Expr) : Ast.Expr := .assign op l r
def run1 (e r : Ast.Expr) : Except UB (Int × Int) := do
  let (w, m') ← asg dm σp sm.1 e
  let x := match w with
    | .int x => x
    | _ => 0
  match ← pval dm σp m' r with
  | .int y | .byte y _ => return (x, y)
  | _ => return (x, 0)

-- §6.5.16.2p3: `E1 op= E2` is `E1 = E1 op (E2)` with `E1` evaluated once
#guard run1 (casn "+=" (deref p) (c 5)) (idx a (c 1)) matches .ok (25, 25)
#guard run1 (casn "*=" (arw ps "y" |> (idx · (c 0))) (mem s' "x")) (idx (mem s' "y") (c 0))
  matches .ok (35, 35)
#guard run1 (casn "<<=" (idx a (c 0)) (c 2)) (idx a (c 0)) matches .ok (40, 40)
-- §6.3.1.3p2: `unsigned char` wraps
#guard run1 (casn "+=" (mem u "b") (c 0xff)) (mem u "i") matches .ok (1, 0x0101)
-- §6.5.5p5: division by zero is undefined
#guard run1 (casn "/=" (deref p) (c 0)) (c 0) matches .error _
-- §6.5.3.1p2 and §6.5.2.4p2: `++E` has the new value, `E--` the old one
#guard run1 (.prefix false (idx p (c 1))) (idx a (c 2)) matches .ok (31, 31)
#guard run1 (.postfix true (idx (mem s' "y") (c 1))) (idx (mem s' "y") (c 1)) matches .ok (8, 7)
-- outside the fragment: `++` on a `const` member, `*=` on a pointer
#guard asgTy dm σp (.prefix false (mem s' "x")) matches none
#guard asgTy dm σp (casn "*=" p (c 1)) matches none

/-- The address the pointer `e` holds after `l`, and the address `l`
gives, relative to `a`. -/
def runP (l e : Ast.Expr) : Except UB (Int × Int) := do
  let (w, m') ← asg dm σp sm.1 l
  let x : Int := match w with
    | .ptr q => q.addr - pbase
    | _ => -1000
  match ← pval dm σp m' e with
  | .ptr q => return (x, q.addr - pbase)
  | .int y | .byte y _ => return (x, y)
  | _ => return (x, 0)

-- §6.5.16.2p3, §6.5.6p8: `p += n` moves `p` by `n` elements
#guard runP (casn "+=" p (c 1)) p matches .ok (8, 8)
#guard runP (casn "-=" p (c 1)) (deref p) matches .ok (0, 10)
#guard runP (casn "+=" p (c 2)) p matches .ok (12, 12)
#guard runP (casn "+=" p (c 3)) p matches .error .outOfBounds
#guard runP (casn "-=" p (neg (c 2))) (deref p) matches .error _
-- §6.5.3.1p2, §6.5.2.4p2: `++p` has the new pointer, `p--` the old one
#guard runP (.prefix false p) (deref p) matches .ok (8, 30)
#guard runP (.postfix true p) (deref p) matches .ok (4, 10)
-- through a member: `s.q` points to `a[2]`
#guard runP (.prefix true (mem s' "q")) (deref (mem s' "q")) matches .ok (4, 20)
-- §6.5.16.1p2: a union is assigned the bytes of another; `s` has a
-- `const` member and is not modifiable (§6.3.2.1p1)
def v' : Ast.Expr := .ident "v"
#guard run1 (asn u v') (mem u "i") matches .ok (0, 0x0304)
#guard asgTy dm σp (asn u v') matches some (.composite .union "U")
#guard asgTy dm σp (asn s' s') matches none
#guard asgTy dm σp (asn (deref ps) s') matches none
#guard asgTy dm σp (asn u s') matches none
-- a pointer to an object that is no array may point one past it (§6.5.6p7)
#guard (runP (.postfix false ps) ps).toOption.isSome

/-! ## Pointers and arrays with side effects -/

/-- The value of `e` as an integer (an address relative to `a`), then
the value of `r` in the memory after it; `none` for unsequenced
accesses, `some (.error _)` for another undefined behaviour. -/
def qrun1 (e r : Ast.Expr) : Option (Except UB (Int × Int)) :=
  match qval dm σp sm.1 e with
  | .error .unseq | .error .room => none
  -- a mistake of the semantics: a value that no test expects
  | .error .clobbered => some (.ok (987654321, 0))
  | .error (.ub u) => some (.error u)
  | .ok (w, m', _) =>
    let x : Int := match w with
      | .int x => x
      | .ptr q => q.addr - pbase
      | _ => 0
    match pval dm σp m' r with
    | .ok (.int y) => some (.ok (x, y))
    | .ok (.ptr q) => some (.ok (x, q.addr - pbase))
    | .ok _ => some (.ok (x, 0))
    | .error u => some (.error u)

-- §6.5.2.4p2: `*p++` is the object `p` pointed to; `p` is moved
#guard qrun1 (deref (.postfix false p)) p matches some (.ok (20, 8))
#guard qrun1 (asn (deref (.postfix false p)) (c 7)) (idx a (c 1)) matches some (.ok (7, 7))
-- §6.5.16p3: `E1 = E2 = E3` stores right to left
#guard qrun1 (asn (idx a (c 0)) (asn (idx a (c 2)) (c 5))) (bin .add (idx a (c 0)) (idx a (c 2)))
  matches some (.ok (5, 10))
-- §6.5.17p2: the comma orders the store before the read
#guard qrun1 (.comma (asn (idx a (c 0)) (c 1)) (idx a (c 0))) (c 0) matches some (.ok (1, 0))
-- §6.5p2: a store and a read of the same bytes, unsequenced
#guard qrun1 (bin .add (.postfix false (idx a (c 0))) (idx a (c 0))) (c 0) matches none
#guard qrun1 (asn (deref p) (.postfix false (idx a (c 1)))) (c 0) matches none
-- through different lvalues: `p[0]` is `a[1]`, and the members of a union
-- overlap; `u.b` is read before `u.i` is stored (§6.5.16p3)
#guard qrun1 (bin .add (asn (idx p (c 0)) (c 1)) (idx a (c 1))) (c 0) matches none
#guard qrun1 (bin .add (mem u "i") (asn (mem u "b") (c 1))) (c 0) matches none
#guard qrun1 (asn (mem u "i") (mem u "b")) (mem u "i") matches some (.ok (2, 2))
-- bytes that do not overlap: `a[0]` and `a[1]`
#guard qrun1 (bin .add (.prefix false (idx a (c 0))) (.prefix false (idx a (c 1)))) (c 0)
  matches some (.ok (32, 0))
-- §6.5.16.2p3: `E1 += E2` reads `E1`, which `E2` must not modify
#guard qrun1 (casn "+=" (idx a (c 0)) (asn (idx a (c 0)) (c 1))) (c 0) matches none
#guard qrun1 (casn "+=" (idx a (c 0)) (asn (idx a (c 1)) (c 1))) (idx a (c 0))
  matches some (.ok (11, 11))
-- undefined behaviour of the operators, as before
#guard qrun1 (idx a (.postfix false (idx a (c 0)))) (c 0) matches some (.error .outOfBounds)

/-! ### Compound literals -/

/-- `σp` with the object of a compound literal, of type `t`, `const` or
not, where `s` is: the declaration of the literal's object, which
`Ast.nameUnit` puts before the block item, has been reached
(§6.5.2.5p5). -/
def σl (t : CType) (q : Qual := {}) : PEnv := σp.bind (Elab.litName 0) (.obj t q sm.2.1)

/-- `(T){ x }`, named, with `T` the type name of the specifiers `specs`
and `ptrs` pointer declarators. -/
def lit (specs : List Ast.Spec) (ptrs : Nat) (x : Ast.Expr) : Ast.Expr :=
  .compound (.mk specs (.mk (List.replicate ptrs []) (.ident (Elab.litName 0))))
    [.mk [] (.expr x)] false

/-- `qrun1` with `σl`. -/
def qrunL (σ : PEnv) (e r : Ast.Expr) : Option (Except UB (Int × Int)) :=
  match qval dm σ sm.1 e with
  | .error .unseq | .error .room => none
  -- a mistake of the semantics: a value that no test expects
  | .error .clobbered => some (.ok (987654321, 0))
  | .error (.ub u) => some (.error u)
  | .ok (w, m', _) =>
    let x : Int := match w with
      | .int x => x
      | .ptr q => q.addr - pbase
      | _ => 0
    match pval dm σ m' r with
    | .ok (.int y) => some (.ok (x, y))
    | .ok (.ptr q) => some (.ok (x, q.addr - pbase))
    | .ok _ => some (.ok (x, 0))
    | .error u => some (.error u)

def vInt : Ast.Expr := mem (.ident "s") "x"
def tI : CType := .int .int
def tIP : CType := .pointer {} (.int .int)

-- §6.5.2.5p4: `(int){ a[1] + 1 }` is an lvalue of type `int` whose object
-- holds the value of the initializer (§6.7.9p11), in the object of `s`
#guard qty dm (σl tI) (lit [.prim "int"] 0 (bin .add (idx a (c 1)) (c 1))) matches some (.lv (.int .int) ⟨false, false⟩)
#guard qrunL (σl tI) (lit [.prim "int"] 0 (bin .add (idx a (c 1)) (c 1))) vInt matches some (.ok (21, 21))
-- converted as for assignment (§6.5.16.1p2): `(unsigned char){ 0x1ff }`
#guard qrunL (σl (.int .uchar)) (lit [.prim "unsigned", .prim "char"] 0 (c 0x1ff)) (c 0) matches some (.ok (0xff, 0))
-- `const` is kept (§6.5.2.5p4, §6.7.3), and makes the literal unmodifiable
#guard qty dm (σl tI { const := true }) (lit [.qual "const", .prim "int"] 0 (c 1)) matches some (.lv (.int .int) ⟨true, false⟩)
#guard qty dm (σl tI { const := true }) (asn (lit [.qual "const", .prim "int"] 0 (c 1)) (c 2)) matches none
-- the literal is modifiable, and its initialization is done before (§6.5.16p3)
#guard qrunL (σl tI) (asn (lit [.prim "int"] 0 (c 1)) (c 2)) vInt matches some (.ok (2, 2))
-- `&(int){ 3 }` points to the object, and `*&(int){ 3 }` is it (§6.5.3.2p3)
#guard qrunL (σl tI) (deref (.unary "&" (lit [.prim "int"] 0 (c 3)))) vInt matches some (.ok (3, 3))
-- `(int *){ a }`: an array converted to a pointer (§6.3.2.1p3)
#guard qty dm (σl tIP) (lit [.prim "int"] 1 a) matches some (.lv (.pointer _ (.int .int)) ⟨false, false⟩)
#guard qrunL (σl tIP) (deref (lit [.prim "int"] 1 (bin .add a (c 2)))) (c 0) matches some (.ok (30, 0))
-- `(int *){ 0 }`: a null pointer constant (§6.3.2.3p3)
#guard qty dm (σl tIP) (lit [.prim "int"] 1 (c 0)) matches some (.lv (.pointer _ (.int .int)) ⟨false, false⟩)
-- §6.5p2: the initializer and another operand, unsequenced
#guard qrunL (σl tI) (bin .add (lit [.prim "int"] 0 (.postfix false (idx a (c 0)))) (idx a (c 0))) (c 0)
  matches none
-- and the initialization of the object and another access to it
#guard qrunL (σl tI) (bin .add (lit [.prim "int"] 0 (c 1)) vInt) (c 0) matches none
-- outside the fragment: no object for the literal, a pointer from an integer
-- that is not a null pointer constant, and a list of two initializers for
-- a scalar (§6.7.9p11)
#guard qty dm σp (lit [.prim "int"] 0 (c 1)) matches none
#guard qty dm (σl tIP) (lit [.prim "int"] 1 (c 1)) matches none
#guard qty dm (σl tI) (.compound (.mk [.prim "int"] (.mk [] (.ident (Elab.litName 0))))
  [.mk [] (.expr (c 1)), .mk [] (.expr (c 2))] false) matches none

/-! ### Calls -/

/-- `σp` with the functions `int add(int, int)`, which adds, and
`int *at(int *)`, which returns its argument. -/
def σf : PEnv :=
  { σp with
    ids := fun y =>
      if y == "add" then some (.fn "add" (.int .int) [.int .int, .int .int] false)
      else if y == "at" then some (.fn "at" (.pointer {} (.int .int)) [.pointer {} (.int .int)] false)
      else σp.ids y
    call := fun g vs m => match g, vs with
      | "add", [.int x, .int y] => .ok (some (.int (x + y)), m)
      | "at", [v] => .ok (some v, m)
      | _, _ => .error .unseq }

def call (f : String) (args : List Ast.Expr) : Ast.Expr := .call (.ident f) args

/-- The value of `e` under `σf` as an integer, or the address relative
to `a`; `none` for unsequenced accesses. -/
def qrunF (e : Ast.Expr) : Option (Except UB Int) :=
  match qval dm σf sm.1 e with
  | .error .unseq | .error .room => none
  -- a mistake of the semantics: a value that no test expects
  | .error .clobbered => some (.ok 987654321)
  | .error (.ub u) => some (.error u)
  | .ok (.int x, _, _) => some (.ok x)
  | .ok (.ptr q, _, _) => some (.ok (q.addr - pbase))
  | .ok _ => some (.ok 0)

-- §6.5.2.2p2, p7: as many arguments as parameters, each assignable to
-- its parameter; the call has the type the function returns (p5)
#guard qty dm σf (call "add" [c 1, c 2]) matches some (.rv (.int .int))
#guard qty dm σf (call "add" [c 1, c 2 .long]) matches some (.rv (.int .int))
#guard (qty dm σf (call "add" [c 1])).isNone
#guard (qty dm σf (call "add" [c 1, p])).isNone
#guard qty dm σf (call "at" [p]) matches some (.rv (.pointer _ (.int .int)))
#guard (qty dm σf (call "at" [c 1])).isNone
#guard (qty dm σf (call "a" [c 0])).isNone
-- the arguments are evaluated, then the function called (§6.5.2.2p10)
#guard qrunF (call "add" [c 40, c 2]) matches some (.ok 42)
#guard qrunF (call "add" [idx a (c 0), idx a (c 1)]) matches some (.ok 30)
#guard qrunF (deref (call "at" [p])) matches some (.ok 20)
-- §6.5p2: the arguments are unsequenced
#guard qrunF (call "add" [asn (idx a (c 0)) (c 1), idx a (c 0)]) matches none
#guard qrunF (call "add" [asn (idx a (c 0)) (c 1), idx a (c 1)]) matches some (.ok 21)

/-- The theorem applies: the core expression the elaborator gives for an
assignment of the fragment gives the value and the memory `asg` gives. -/
example (n : Nat) (e : Ast.Expr) (t : CType) (s : Elab.St) (ctx : Ctx Stmt) (env : C.Env)
    (ha : PAgrees dm σp s ctx env) (hc : ctx.dm = dm) (ht : asgTy dm σp e = some t)
    {v : Elab.EV} {s' : Elab.St} (he : Elab.elabExpr n e s = .ok (v, s')) :
    v.t = t ∧ MEv dm ctx env v.e t (fun m => asg dm σp m e) :=
  elab_pasg psane_lp64 hc ha ht he

/-- The theorem applies: the core expression the elaborator gives for an
expression of the fragment with side effects gives the value and the
memory `qval` gives. -/
example (n : Nat) (e : Ast.Expr) (c : Cl) (s : Elab.St) (ctx : Ctx Stmt) (env : C.Env)
    (ha : PAgrees dm σp s ctx env) (hc : ctx.dm = dm) (ht : qty dm σp e = some c)
    {v w : Elab.EV} {s' s'' : Elab.St} (he : Elab.elabExpr n e s = .ok (v, s'))
    (hr : Elab.rval v s' = .ok (w, s'')) :
    QR dm ctx env w.e c.vt (fun m => qval dm σp m e) :=
  ((elab_peff psane_lp64 hc e n ha ht he).rval psane_lp64 hc ha ht hr).2.2.2.2


/-! ## Statements over pointers -/

/-- `*p++ = 0;` -/
def clr : Ast.Stmt := .expr (some (asn (deref (.postfix false p)) (c 0)))

/-- `while (p != a + 3) *p++ = 0;` -/
def ploop : Ast.Stmt := .while (bin .ne p (bin .add a (c 3))) clr

/-- The memory after `*p++ = 0` from the memory `m`, or `m`. -/
def pclr (m : Mem) : Mem := ((peff dm σp m (asn (deref (.postfix false p)) (c 0))).toOption).getD m

#guard pstmtOk dm σp ploop
-- §6.8.4.1p1: a pointer is a scalar; a structure is not
#guard pstmtOk dm σp (.ifThen p clr)
#guard !pstmtOk dm σp (.ifThen s' clr)
-- §6.8.3p2: an expression statement of structure type
#guard pstmtOk dm σp (.expr (some (asn u v')))
-- §6.8.4.1p2: a pointer to an object compares unequal to 0
#guard pcval dm σp sm.1 p matches .ok (1, _)
#guard pcval dm σp sm.1 (bin .ne p (bin .add a (c 3))) matches .ok (1, _)
-- §6.8.5.1p1: the loop clears `a[1]` and `a[2]` and leaves `p` at `a + 3`
#guard (readInt dm (pclr (pclr sm.1)) .int { arr.2.1 with addr := arr.2.1.addr + 4 },
  readInt dm (pclr (pclr sm.1)) .int { arr.2.1 with addr := arr.2.1.addr + 8 },
  readInt dm (pclr (pclr sm.1)) .int arr.2.1) matches (.ok 0, .ok 0, .ok 10)
example : PExec dm σp sm.1 ploop (.ok .normal (pclr (pclr sm.1))) :=
  .whileNext (x := 1) (m1 := sm.1) rfl (by decide) (.expr rfl) (by decide) <|
  .whileNext (x := 1) (m1 := pclr sm.1) rfl (by decide) (.expr rfl) (by decide) <|
  .whileF rfl

/-- The theorem applies: an execution of a statement of the fragment that
completes from a small memory, the elaborator's core statement gives. -/
example (n : Nat) (st : Ast.Stmt) (s s' : Elab.St) (ctx : Ctx Stmt) (env : C.Env) (cs : Stmt)
    (ha : PAgrees dm σp s ctx env) (hc : ctx.dm = dm) (hok : pstmtOk dm σp st = true)
    (he : Elab.elabStmt n st s = .ok (cs, s')) (m m' : Mem) (o : Out) (hm : Small dm ctx m)
    (hr : PExec dm σp m st (.ok o m')) :
    ∃ f, Interp.execStmt ctx env f cs none m = coreOut (.ok o m') :=
  (elab_pstmt psane_lp64 hc hok ha he hm hr).2


/-! ## `switch`, labels, `goto` and `return` -/

/-- `a[0] = 1;` -/
def set1 : Ast.Stmt := .expr (some (asn (idx a (c 0)) (c 1)))

/-- `switch (a[0]) { case 10: *p++ = 0; case 20: a[0] = 1; break; default: a[0] = 2; }` -/
def sw : Ast.Stmt := .switch (idx a (c 0)) (.compound
  [.stmt 1 (.case (c 10) clr), .stmt 2 (.case (c 20) set1), .stmt 3 .break,
   .stmt 4 (.default (.expr (some (asn (idx a (c 0)) (c 2)))))])

/-- The memory after `a[0] = 1` from the memory `m`, or `m`. -/
def pset1 (m : Mem) : Mem := ((peff dm σp m (asn (idx a (c 0)) (c 1))).toOption).getD m

/-- An execution that completes, in which no `goto` is caught. -/
theorem lrun {m : Mem} {st : Ast.Stmt} {t : Option Tgt} {o : Out} {m' : Mem}
    (h : LExec dm σp m st t (.ok o m')) : LRun dm σp m st t (.ok o m') :=
  .run h (.pass fun _ _ h => nomatch h)

/-- `lrun` for block items. -/
theorem lruni {σ : PEnv} {ps : List Pointer} {m : Mem} {items : List Ast.BlockItem}
    {t : Option Tgt} {o : Out} {m' : Mem}
    (h : LItems dm σ ps m items t (.ok o m')) : LItemsRun dm σ ps m items t (.ok o m') :=
  .run h (.pass fun _ _ h => nomatch h)

/-- A block that declares no objects. -/
theorem lblk {m : Mem} {items : List Ast.BlockItem} {t : Option Tgt} {r : LRes}
    (hb : blockTys dm σp.enter items = []) (h : LItemsRun dm σp.enter [] m items t r) :
    LExec dm σp m (.compound items) t r := by
  cases t with
  | none => have := LExec.block (dm := dm) (by rw [hb]; rfl) h; rwa [lkill_nil] at this
  | some _ => have := LExec.blockL (dm := dm) (by rw [hb]; rfl) h; rwa [lkill_nil] at this

#guard lstmtOk dm σp sw
-- §6.8.4.2p1: the controlling expression has integer type
#guard !lstmtOk dm σp (.switch p .break)
-- §6.8.4.2p3: the labels of a nested `switch` are its own
#guard hasL dm PEnv.noIds (.case .int 10) (.compound [.stmt 1 (.case (c 10) .break)])
#guard !hasL dm PEnv.noIds (.case .int 10) (.compound [.stmt 1 (.switch a (.case (c 10) .break))])
-- but its ordinary labels are not (§6.8.6.1p1)
#guard hasL dm PEnv.noIds (.named "L") (.compound [.stmt 1 (.switch a (.labeled "L" .break))])
-- §6.8.4.2p4: control jumps to `case 10`, falls through to `case 20`, and
-- `break` ends the `switch` (§6.8.6.3p2)
#guard (readInt dm (pset1 (pclr sm.1)) .int arr.2.1,
  readInt dm (pset1 (pclr sm.1)) .int { arr.2.1 with addr := arr.2.1.addr + 4 })
  matches (.ok 1, .ok 0)
example : LRun dm σp sm.1 sw none (.ok .normal (pset1 (pclr sm.1))) :=
  .run (r0 := .ok .normal (pset1 (pclr sm.1)))
    (.switchCase (k := .int) (x := 10) (m1 := sm.1) (r := .ok .brk (pset1 (pclr sm.1)))
      rfl rfl (by decide) <|
    lrun <| lblk rfl <| lruni <| .nextL (by decide) (lrun <| .caseHit (by decide) (lrun <| .expr rfl)) <|
    lruni <| .next (lrun <| .case (lrun <| .expr rfl)) <|
    lruni <| .stop (lrun .brk) (by intro _ h; cases h))
    (.pass fun _ _ h => nomatch h)

/-- `{ goto L; a[0] = 2; L: a[0] = 1; }` -/
def gt : Ast.Stmt := .compound
  [.stmt 1 (.goto "L"), .stmt 2 (.expr (some (asn (idx a (c 0)) (c 2)))), .stmt 3 (.labeled "L" set1)]

#guard lstmtOk dm σp gt
#guard lstmtOk dm σp (.return none)
-- §6.8.6.4p3: `return a[0];` in a function that returns `char` converts
-- the value as if by assignment
#guard lstmtOk dm { σp with ret := .int .schar } (.return (some (idx a (c 0))))
#guard !lstmtOk dm σp (.return (some (idx a (c 0))))
-- a pointer is returned from a function that returns its type, not `int`
#guard lstmtOk dm { σp with ret := .pointer {} (.int .int) } (.return (some p))
#guard !lstmtOk dm { σp with ret := .int .int } (.return (some p))
example : LRun dm { σp with ret := .int .schar } sm.1 (.return (some (c 300))) none
    (.jump (.ret (some (.int .schar, .int 44))) sm.1) :=
  .run (.retv rfl) (.pass fun _ _ h => by cases h)
-- §6.8.6.1p2: `goto L` jumps out of its statement to the block, which
-- runs again from `L`: `a[0] = 2` is skipped
example : LRun dm σp sm.1 gt none (.ok .normal (pset1 sm.1)) :=
  lrun <| lblk rfl <| .run
    (.stop (.run .goto (.pass fun _ _ h => by cases h; rfl)) (by intro _ h; cases h))
    (.again (by decide) <|
      lruni <| .skipL (by decide) <| lruni <| .skipL (by decide) <|
      lruni <| .nextL (by decide) (lrun <| .labeledHit (lrun <| .expr rfl)) (lruni .nil))
-- `return` jumps out of every statement around it (§6.8.6.4p2)
example : LRun dm σp sm.1 (.while (c 1) (.return none)) none (.jump (.ret none) sm.1) :=
  .run (.whileBodyErr (x := 1) rfl (by decide) (.run .ret (.pass fun _ _ h => nomatch h)) rfl)
    (.pass fun _ _ h => nomatch h)

/-! ## Declarations in blocks -/

/-- `specs x;`, with the pointer declarators `ptrs`. -/
def dcl (specs : List Ast.Spec) (ptrs : List (List String)) (x : String) : Ast.Decl :=
  .decl specs [⟨.mk ptrs (.ident x), none⟩]

-- §6.7.2p2: the type specifiers name a type in any order
#guard (ldecl (lsize dm fun _ => none) (fun _ => none) (fun _ => none) (dcl [.prim "long", .prim "unsigned", .prim "int"] [] "x")).map
  (·.2.1)
  == some (.int .ulong)
#guard (ldecl (lsize dm fun _ => none) (fun _ => none) (fun _ => none) (dcl [.prim "int", .qual "const", .prim "short"] [] "x")).map
  (·.2.2.1)
  == some { const := true }
#guard ldecl (lsize dm fun _ => none) (fun _ => none) (fun _ => none) (dcl [.prim "long", .prim "long", .prim "long"] [] "x") |>.isNone
#guard ldecl (lsize dm fun _ => none) (fun _ => none) (fun _ => none) (dcl [.prim "signed", .prim "unsigned"] [] "x") |>.isNone
-- §6.7.6.1p1: `const int *const *p` is a pointer to a `const` pointer to
-- `const int`, and is not `const`
#guard (ldecl (lsize dm fun _ => none) (fun _ => none) (fun _ => none) (dcl [.qual "const", .prim "int"] [["const"], []] "p")).map (·.2.1)
  == some (.pointer { const := true } (.pointer { const := true } (.int .int)))
#guard (ldecl (lsize dm fun _ => none) (fun _ => none) (fun _ => none) (dcl [.qual "const", .prim "int"] [["const"], []] "p")).map
  (·.2.2.1) == some {}
-- §6.7.2.3p7: `struct S` names the structure type the tag `S` in scope
-- declares, `const` or not; a tag of a union is not a structure tag
-- (§6.7.2.3p2), and a tag not in scope is not of the fragment
#guard (ldecl (lsize dm fun _ => none) (fun t => if t = "S" then some (.struct, "S.1") else none) (fun _ => none)
  (dcl [.qual "const", .suRef false "S"] [] "x")).map (·.2.1) == some (.composite .struct "S.1")
#guard (ldecl (lsize dm fun _ => none) (fun t => if t = "S" then some (.struct, "S.1") else none) (fun _ => none)
  (dcl [.suRef false "S", .qual "const"] [[]] "p")).map (·.2.1)
  == some (.pointer { const := true } (.composite .struct "S.1"))
#guard ldecl (lsize dm fun _ => none) (fun t => if t = "S" then some (.struct, "S.1") else none) (fun _ => none)
  (dcl [.suRef true "S"] [] "x") |>.isNone
#guard ldecl (lsize dm fun _ => none) (fun _ => none) (fun _ => none) (dcl [.suRef false "S"] [] "x") |>.isNone
#guard ldecl (lsize dm fun _ => none) (fun t => if t = "S" then some (.struct, "S.1") else none) (fun _ => none)
  (dcl [.suRef false "S", .prim "int"] [] "x") |>.isNone
-- §6.7.8p3: a typedef name names its type, `const` if it is or if the
-- specifiers have `const`; an identifier that is no typedef name does not
#guard (ldecl (lsize dm fun _ => none) (fun _ => none)
  (fun y => if y = "T" then some (.array (.int .int) 3, {}) else none)
  (dcl [.typedefName "T", .qual "const"] [] "x")).map (fun r => (r.2.1, r.2.2.1))
  == some (.array (.int .int) 3, { const := true })
#guard ldecl (lsize dm fun _ => none) (fun _ => none) (fun _ => none)
  (dcl [.typedefName "T"] [] "x") |>.isNone

-- §6.2.4p6: a block allocates its objects as it is entered, an object
-- declared without an initializer is indeterminate when its declaration
-- is reached, and the lifetimes of the objects end with the block
example : ∃ m', LRun dm σp sm.1 (.compound [.decl 1 (dcl [.prim "int"] [] "x")]) none
    (.ok .normal m') :=
  ⟨_, lrun <| .block rfl <| lruni <| .decl rfl rfl (lruni .nil)⟩

-- §6.2.1p4, p7: the identifier is in scope after its declaration, also
-- in nested blocks, and hides the one of an enclosing scope
def xi : Ast.Expr := .ident "x"
#guard lstmtOk dm σp (.compound [.decl 1 (dcl [.prim "int"] [] "x"),
  .stmt 2 (.expr (some (asn xi (c 1)))), .stmt 3 (.compound [.stmt 4 (.expr (some xi))])])
#guard lstmtOk dm σp (.compound [.decl 1 (dcl [.prim "int"] [["const"]] "a"),
  .stmt 2 (.expr (some (asn (deref a) (c 1))))])
#guard !lstmtOk dm σp (.compound [.decl 1 (dcl [.prim "int"] [] "a"),
  .stmt 2 (.expr (some (idx a (c 0))))])
#guard !lstmtOk dm σp (.compound [.stmt 1 (.expr (some (asn xi (c 1)))),
  .decl 2 (dcl [.prim "int"] [] "x")])
/-- `specs x = e;`, with the pointer declarators `ptrs`. -/
def dcli (specs : List Ast.Spec) (ptrs : List (List String)) (x : String) (e : Ast.Expr) : Ast.Decl :=
  .decl specs [⟨.mk ptrs (.ident x), some (.expr e)⟩]

-- §6.7.9p11: an initializer converted as for simple assignment, also of
-- a `const` object, in the scope of the identifier (§6.2.1p7)
#guard lstmtOk dm σp (.compound [.decl 1 (dcli [.prim "short"] [] "x" (c 70000)),
  .decl 2 (dcli [.qual "const", .prim "int"] [] "y" (bin .add xi (c 1))),
  .decl 3 (dcli [.prim "int"] [[]] "q" (addr (idx a (c 1)))),
  .stmt 4 (.expr (some (asn (deref (.ident "q")) (.ident "y"))))])
#guard lstmtOk dm σp (.compound [.decl 1 (dcli [.prim "int"] [] "x" xi)])
-- §6.7.9p11: the initializer of a scalar may be enclosed in braces
#guard lstmtOk dm σp (.compound [.decl 1 (.decl [.prim "int"]
  [⟨.mk [] (.ident "x"), some (.list [.mk [] (.expr (c 1))] true)⟩])])
-- not of the fragment: a pointer of another type, two pairs of braces, a
-- list of two, an assignment to a `const` object
#guard !lstmtOk dm σp (.compound [.decl 1 (dcli [.prim "long"] [[]] "q" (addr (idx a (c 1))))])
#guard !lstmtOk dm σp (.compound [.decl 1 (.decl [.prim "int"]
  [⟨.mk [] (.ident "x"), some (.list [.mk [] (.list [.mk [] (.expr (c 1))] false)] false)⟩])])
#guard !lstmtOk dm σp (.compound [.decl 1 (.decl [.prim "int"]
  [⟨.mk [] (.ident "x"), some (.list [.mk [] (.expr (c 1)), .mk [] (.expr (c 2))] false)⟩])])
#guard !lstmtOk dm σp (.compound [.decl 1 (dcli [.qual "const", .prim "int"] [] "y" (c 1)),
  .stmt 2 (.expr (some (asn (.ident "y") (c 2))))])

-- §6.2.4p6: the initialization is performed where the declaration is
-- reached
example : ∃ m', LRun dm σp sm.1 (.compound [.decl 1 (dcli [.prim "int"] [] "x" (c 5))]) none
    (.ok .normal m') :=
  ⟨_, lrun <| .block rfl <| lruni <| .declI rfl rfl (lruni .nil)⟩

/-- `int x[n1][n2]…;`. -/
def dcla (x : String) (ns : List Nat) : Ast.Decl :=
  .decl [.prim "int"] [⟨.mk [] (ns.foldl (fun d n => .array d [] (some (c n))) (.ident x)), none⟩]

-- §6.7.6.2p3: objects of array type in a block, whose elements are used
-- as those of an object of the program
#guard lstmtOk dm σp (.compound [.decl 1 (dcla "b" [3]),
  .stmt 2 (.expr (some (asn (idx (.ident "b") (c 1)) (c 4)))),
  .stmt 3 (.expr (some (asn (idx a (c 0)) (idx (.ident "b") (c 1)))))])
#guard lstmtOk dm σp (.compound [.decl 1 (dcla "b" [2, 3]),
  .stmt 2 (.expr (some (asn (idx (idx (.ident "b") (c 1)) (c 2)) (c 4))))])
#guard lstmtOk dm σp (.compound [.decl 1 (.decl [.prim "int"]
  [⟨.mk [[]] (.array (.ident "q") [] (some (c 2))), none⟩]),
  .stmt 2 (.expr (some (asn (idx (.ident "q") (c 1)) (addr (idx a (c 0))))))])
-- a size that is an integer constant expression (§6.6p6, §6.7.6.2p1)
#guard lstmtOk dm σp (.compound [.decl 1 (.decl [.prim "int"]
  [⟨.mk [] (.array (.ident "b") [] (some (bin .add (c 1) (c 1)))), none⟩])])
-- not of the fragment: a size of zero, a size that is not a constant
-- expression (§6.6p3), no size, an expression as initializer (§6.7.9p16),
-- an assignment to an array
#guard !lstmtOk dm σp (.compound [.decl 1 (dcla "b" [0])])
#guard !lstmtOk dm σp (.compound [.decl 1 (.decl [.prim "int"]
  [⟨.mk [] (.array (.ident "b") [] (some (.comma (c 1) (c 1)))), none⟩])])
#guard !lstmtOk dm σp (.compound [.decl 1 (.decl [.prim "int"]
  [⟨.mk [] (.array (.ident "b") [] (some (bin .sub (c 1) (c 1)))), none⟩])])
#guard !lstmtOk dm σp (.compound [.decl 1 (.decl [.prim "int"]
  [⟨.mk [] (.array (.ident "b") [] none), none⟩])])
#guard !lstmtOk dm σp (.compound [.decl 1 (.decl [.prim "int"]
  [⟨.mk [] (.array (.ident "b") [] (some (c 2))), some (.expr (c 1))⟩])])
#guard !lstmtOk dm σp (.compound [.decl 1 (dcla "b" [3]),
  .stmt 2 (.expr (some (asn (.ident "b") (.ident "b"))))])

/-- `int x[n] = {e1, …};`. -/
def dcll (x : String) (n : Nat) (es : List Ast.Expr) : Ast.Decl :=
  .decl [.prim "int"] [⟨.mk [] (.array (.ident x) [] (some (c n))),
    some (.list (es.map fun e => .mk [] (.expr e)) false)⟩]

-- §6.7.9p17, p21: a list initializes the first elements of an array, and
-- the others get zero; an expression of the list may be in braces
-- (§6.7.9p11), and an element may be a pointer, which gets a null pointer
#guard lstmtOk dm σp (.compound [.decl 1 (dcll "b" 3 [c 1, idx a (c 1)]),
  .stmt 2 (.expr (some (asn (idx a (c 0)) (idx (.ident "b") (c 2)))))])
#guard lstmtOk dm σp (.compound [.decl 1 (dcll "b" 2 [c 1, bin .add (idx (.ident "b") (c 0)) (c 1)])])
#guard lstmtOk dm σp (.compound [.decl 1 (.decl [.prim "int"]
  [⟨.mk [] (.array (.ident "b") [] (some (c 2))),
    some (.list [.mk [] (.list [.mk [] (.expr (c 1))] false)] true)⟩])])
#guard lstmtOk dm σp (.compound [.decl 1 (.decl [.prim "int"]
  [⟨.mk [[]] (.array (.ident "q") [] (some (c 2))), some (.list [.mk [] (.expr (addr (idx a (c 1))))] false)⟩])])
-- §6.7.9p6, p17: a designator `[1]` initializes element 1; §6.7.9p20:
-- an array of arrays from a list without inner braces
#guard lstmtOk dm σp (.compound [.decl 1 (.decl [.prim "int"]
  [⟨.mk [] (.array (.ident "b") [] (some (c 2))),
    some (.list [.mk [.index (c 1)] (.expr (c 1))] false)⟩])])
#guard lstmtOk dm σp (.compound [.decl 1 (.decl [.prim "int"]
  [⟨.mk [] (.array (.array (.ident "b") [] (some (c 2))) [] (some (c 2))),
    some (.list [.mk [] (.expr (c 1))] false)⟩])])
-- not of the fragment: more expressions than elements (§6.7.9p2), no
-- expression, a designator past the end (§6.7.9p6), an expression of
-- another type
#guard !lstmtOk dm σp (.compound [.decl 1 (dcll "b" 2 [c 1, c 2, c 3])])
#guard !lstmtOk dm σp (.compound [.decl 1 (dcll "b" 2 [])])
#guard !lstmtOk dm σp (.compound [.decl 1 (.decl [.prim "int"]
  [⟨.mk [] (.array (.ident "b") [] (some (c 2))),
    some (.list [.mk [.index (c 2)] (.expr (c 1))] false)⟩])])
#guard !lstmtOk dm σp (.compound [.decl 1 (dcll "b" 2 [addr (idx a (c 1))])])

-- `int b[3] = {7};` stores 0 in `b[1]` and `b[2]`, then 7 in `b[0]`
example : ∃ m', LRun dm σp sm.1 (.compound [.decl 1 (dcll "b" 3 [c 7])]) none
    (.ok .normal m') :=
  ⟨_, lrun <| .block rfl <| lruni <| .declI rfl rfl (lruni .nil)⟩

/-- `struct T { char c; int i; long *q; }`, laid out as on LP64, with the
tag `T` in scope. -/
def σT : PEnv where
  ids _ := none
  tags := (TypeEnv.define dm [] { kind := .struct, tag := "T", members :=
    [⟨"c", .int .char⟩, ⟨"i", .int .int⟩, ⟨"q", .pointer {} (.int .long)⟩] }).getD []
  stags t := if t = "T" then some (.struct, "T") else none

/-- `struct T x = { es };` -/
def dclT (x : String) (es : List Ast.Expr) : Ast.Decl :=
  .decl [.suRef false "T"] [⟨.mk [] (.ident x), some (.list (es.map fun e => .mk [] (.expr e)) false)⟩]

-- §6.7.9p17, p21: a list initializes the first members of a structure, and
-- the others get zero
#guard lstmtOk dm σT (.compound [.decl 1 (dclT "t" [c 1, c 2])])
#guard lstmtOk dm σT (.compound [.decl 1 (dclT "t" [c 1])])
-- not of the fragment: more expressions than members (§6.7.9p2), no
-- expression, a structure with a member that is no scalar
#guard !lstmtOk dm σT (.compound [.decl 1 (dclT "t" [c 1, c 2, c 3, c 4])])
#guard !lstmtOk dm σT (.compound [.decl 1 (dclT "t" [])])
-- a structure with an array member (§6.7.9p17)
#guard linitIOk dm σp (.composite .struct "S") (.list [.mk [] (.expr (c 1))] false)

-- `struct T t = {7};` stores zero in `t.i` and `t.q`, then 7 in `t.c`
example : ∃ m', LRun dm σT sm.1 (.compound [.decl 1 (dclT "t" [c 7])]) none
    (.ok .normal m') :=
  ⟨_, .run (.block rfl <| lruni <| .declI rfl rfl (lruni .nil)) (.pass fun _ _ h => nomatch h)⟩

-- §6.8.5.3p1: the declaration of a `for` statement declares objects whose
-- scope is the loop
#guard lstmtOk dm σp (.forDecl (dcli [.prim "int"] [] "i" (c 0)) (some (bin .lt (.ident "i") (c 4)))
  (some (asn (.ident "i") (bin .add (.ident "i") (c 1))))
  (.expr (some (asn (idx a (.ident "i")) (.ident "i")))))
#guard lstmtOk dm σp (.forDecl (.decl [.prim "int"] [⟨.mk [] (.ident "i"), none⟩]) none none .break)
#guard !lstmtOk dm σp (.compound [.stmt 1 (.forDecl (dcli [.prim "int"] [] "i" (c 0)) none none .break),
  .stmt 2 (.expr (some (.ident "i")))])
#guard !lstmtOk dm σp (.forDecl (.decl [.storage "static", .prim "int"]
  [⟨.mk [] (.ident "i"), none⟩]) none none .break)

-- `for (int i = 0; ; ) break;` runs as `{ int i = 0; for (; ; ) break; }`
example : ∃ m', LRun dm σp sm.1 (.forDecl (dcli [.prim "int"] [] "i" (c 0)) none none .break)
    none (.ok .normal m') :=
  ⟨_, lrun <| .forDecl <| .block rfl <| lruni <| .declI rfl rfl <| lruni <|
    .next (.run (.forBrk (x := 1) rfl (by decide) (.run .brk (.pass fun _ _ h => nomatch h)))
      (.pass fun _ _ h => nomatch h)) (lruni .nil)⟩

/-- The theorem applies to the fragment with `switch`, `goto` and `return`,
and blocks that declare objects. -/
example (n : Nat) (st : Ast.Stmt) (s s' : Elab.St) (ctx : Ctx Stmt) (env : C.Env) (cs : Stmt)
    (ha : PAgrees dm σp s ctx env) (hc : ctx.dm = dm) (hok : lstmtOk dm σp st = true)
    (htx : TExt (Sem.tagsS dm σp st).tags ctx.tenv)
    (he : Elab.elabStmt n st s = .ok (cs, s')) (m : Mem) (r : LRes) (hm : Small dm ctx m)
    (hr : LRun dm σp m st none r) (hf : r.bad = false) :
    ∃ f, Interp.execStmt ctx env f cs none m = lcoreOut r :=
  (elab_lstmtT psane_lp64 hc hok ha htx he hm hr hf).2

/-! ## Translation units of function definitions (`lunit`) -/

/-- The functions and objects `lunit` reads from a source text, with the
objects at the pointers `ptrs`, after each declaration is given one
declarator (`Ast.splitUnit`), as the end-to-end theorems take it. -/
def lunitIn (ptrs : String → Pointer) (src : String) : Option (List (String × LFun) × List LObj) :=
  match Id.run (safecc.Front.parseFile Target.rv64 (fun _ => (none : Option String)) "main.c"
      (src ++ "\n")) with
  | .ok tu => lunit Target.rv64.dataModel (fun _ => 0) ptrs { ids := fun _ => none } (Ast.splitUnit tu)
  | .error _ => none

/-- The identifiers of the functions `lunit` reads from a source text. -/
def lunitOf (src : String) : Option (List String) :=
  (lunitIn (fun _ => default) src).map (·.1.map (·.1))

/-- The identifiers of the objects `lunit` reads from a source text, each
with whether it has an initializer. -/
def lobjsOf (src : String) : Option (List (String × Bool)) :=
  (lunitIn (fun _ => default) src).map fun r =>
    r.2.map fun o => (o.name, o.init.isSome)

-- a unit has no object of the implementation that keeps a value
#guard (lunitIn (fun _ => default) "int x; int main(void) { return x; }").map
  (·.2.map fun o => (o.name, o.init.isSome)) == some [("x", false)]
#guard (lunitIn (fun _ => default) "int main(void) { return 0; }").map
  (·.2.map (·.name)) == some []

-- recursion: the identifier of a function is in scope in its body (§6.2.1p4)
#guard lunitOf "int fact(int n) { if (n <= 1) return 1; return n * fact(n - 1); }
  int main(void) { return fact(5) - 120; }" == some ["fact", "main"]
#guard lunitOf "int main(void) { int x = 0; for (int i = 0; i < 10; i++) x += i; return x; }"
  == some ["main"]
#guard lunitOf "long add(long a, long b) { return a + b; } int main(void) { return 0; }"
  == some ["add", "main"]
#guard lunitOf "int f(int *p) { *p = 3; return 0; } int main(void) { int x; f(&x); return x; }"
  == some ["f", "main"]
-- two definitions of a function (§6.9p5)
#guard lunitOf "int f(void) { return 1; } int f(void) { return 2; } int main(void) { return f(); }"
  == none
-- a declaration that is not a definition: a forward call (§6.7.6.3, §6.9.1)
#guard lunitOf "int g(int); int main(void) { return g(1); } int g(int x) { return x; }"
  == some ["main", "g"]
-- mutual recursion
#guard lunitOf "int odd(int); int even(int n) { if (n == 0) return 1; return odd(n - 1); }
  int odd(int n) { if (n == 0) return 0; return even(n - 1); }
  int main(void) { return even(10) - 1; }" == some ["even", "odd", "main"]
-- declarations of the same function of the same type, before and after its definition
#guard lunitOf "int g(int x, int); int g(int y, int z); int g(int a, int b) { return a; }
  int main(void) { return g(1, 2); } int g(int, int);" == some ["g", "main"]
-- a declaration of another type than an earlier one (§6.7p4, §6.2.7p2)
#guard lunitOf "int g(int); int g(long); int main(void) { return 0; } int g(int x) { return x; }"
  == none
-- a definition of another type than a declaration before it
#guard lunitOf "int g(int); int g(long x) { return 0; } int main(void) { return 0; }" == none
-- a declared function that the translation unit neither defines nor uses means nothing (`Ast.idleUnit`), one that it uses is
-- outside the fragment, in an expression that is not evaluated too
#guard lunitOf "int g(int); int main(void) { return 0; }" == some ["main"]
#guard lunitOf "int g(int); int main(void) { return g(0); }" == none
#guard lunitOf "int g(int); int main(void) { return sizeof g(0) - 4; }" == none
#guard lunitOf "int g(int); int main(void) { int a = sizeof g(0), g = 0; return g; }" == none
#guard lunitOf "int g(int); int f(int g) { return g; } int main(void) { { int g = f(0); } return f(0); }" == some ["f", "main"]
#guard lunitOf "int g(int); int main(void) { { int g = 0; } return g(0); }" == none
#guard lunitOf "int g(int); int g; int main(void) { return 0; }" == none
-- a declaration of a function defined before, then a second definition (§6.9p3)
#guard lunitOf "int g(void) { return 1; } int g(void); int g(void) { return 2; }
  int main(void) { return g(); }" == none
-- casts (§6.5.4)
#guard lunitOf "int main(void) { long s = 1; return (int)s; }" == some ["main"]
#guard lunitOf "int main(void) { int x = 3; unsigned char *p = (unsigned char *)&x;
  return *p - 3; }" == some ["main"]
#guard lunitOf "int main(void) { int *p = (int *)0; return p == (int *)0; }" == some ["main"]
-- a cast of a pointer to an integer and back (§6.3.2.3p5, p6)
#guard lunitOf "int main(void) { int x = 0; return *(int *)(long)&x; }" == some ["main"]
-- a null pointer constant other than `0` (§6.3.2.3p3)
#guard lunitOf "int main(void) { int *p = (int *)(2 - 2); return p == (int *)0; }" == some ["main"]
-- objects with static storage duration (§6.9.2)
#guard lunitOf "int x = 3; int main(void) { return x - 3; }" == some ["main"]
#guard lobjsOf "int x = 3; int main(void) { return x - 3; }" == some [("x", true)]
-- an array with a list initializer (§6.7.9p17)
#guard lobjsOf "int a[3] = {1, 2, 3}; int main(void) { return a[2] - 3; }" == some [("a", true)]
-- a pointer initialized with the address of an object before it (§6.6p9)
#guard lobjsOf "int x; int *p = &x; int main(void) { *p = 1; return x - 1; }"
  == some [("x", false), ("p", true)]
-- `const` objects (§6.7.3), which start-up places in read-only storage (§6.7.3p6)
#guard lobjsOf "const int c = 1; int main(void) { return c - 1; }" == some [("c", true)]
#guard (lunitIn (fun _ => default) "const int c = 1; int main(void) { return c - 1; }").map
  (·.2.map (·.const)) == some [true]
#guard lobjsOf "const int t[3] = {1, 2, 3}; int main(void) { return t[2] - 3; }"
  == some [("t", true)]
#guard lobjsOf "int x; int *const p = &x; const int z; int main(void) { *p = 1; return x - 1; }"
  == some [("x", false), ("p", true), ("z", false)]
-- an assignment to a `const` object is not (§6.5.16p2, §6.3.2.1p1)
#guard lobjsOf "const int c = 1; int main(void) { c = 2; return c; }" == none
#guard lobjsOf "const int t[2] = {1, 2}; int main(void) { t[0] = 2; return 0; }" == none
-- declarations of an object again (§6.2.2p2, §6.9.2p2): one object, with
-- the initializer of the one declaration that has one
#guard lobjsOf "int x; int x = 1; int main(void) { return x - 1; }" == some [("x", true)]
#guard lobjsOf "int x = 1; int x; int main(void) { return x - 1; }" == some [("x", true)]
-- an object and a function of the same identifier (§6.7p3)
#guard lobjsOf "int f; int f(void) { return 0; } int main(void) { return 0; }" == none

-- identifiers the implementation reserves for its floating helpers (§7.1.3p1)
#guard lunitOf "int __safecc_fp_add(int x) { return x; } int main(void) { return 0; }" == none

/-! ## Constant initializers (`Elab.constVal`, `constVal_eval`) -/

/-- The integer items of the constant initializer of the first object of
a source text, each with its offset (after the arrays of the
string literals, `Ast.strDecls`). -/
def initOf (src : String) : Option (List (Nat × Int)) :=
  match Id.run (safecc.Front.parseFile Target.rv64 (fun _ => (none : Option String)) "main.c"
      (src ++ "\n")) with
  | .ok tu => match Elab.elabUnit Target.rv64.dataModel tu with
    | .ok (p, _) => (p.globals.filter (!·.name.startsWith ".lit")).head?.map
      (·.init.filterMap fun | .int o _ v => some (o, v) | _ => none)
    | .error _ => none
  | .error _ => none

-- the address of a member at an integer address is taken in the address
-- space, as the core takes it: `&p->m` is address 0 here, so `!` gives 1
#guard initOf "struct s { char a; char m; };
  int x = !&((struct s *)(unsigned long)-1)->m; int main(void) { return x; }" == some [(0, 1)]
#guard initOf "struct s { char a; char m; };
  unsigned long x = (unsigned long)&((struct s *)0)->m; int main(void) { return 0; }"
  == some [(0, 1)]

/-! ## Casts -/

/-- The type name of the specifiers `ks` with `n` pointer declarators. -/
def tn (ks : List String) (n : Nat := 0) : Ast.TypeName :=
  .mk (ks.map .prim) (.mk (List.replicate n []) .none)
def cast (t : Ast.TypeName) (e : Ast.Expr) : Ast.Expr := .cast t e

-- §6.5.4p5, §6.3.1.3: a value of the integer type the type name names
#guard qty dm σp (cast (tn ["long"]) (idx a (c 0))) matches some (.rv (.int .long))
#guard qrun1 (cast (tn ["long"]) (idx a (c 0))) (c 0) matches some (.ok (10, 0))
-- §6.3.1.3p2: modulo the width of an unsigned type
#guard qrun1 (cast (tn ["unsigned", "char"]) (c 300)) (c 0) matches some (.ok (44, 0))
-- §6.3.1.3p3: the implementation's choice, modulo the width
#guard qrun1 (cast (tn ["signed", "char"]) (c 200)) (c 0) matches some (.ok (-56, 0))
-- §6.3.1.2p1: to `_Bool`, 1 unless the value is 0
#guard qrun1 (cast (tn ["_Bool"]) (idx a (c 2))) (c 0) matches some (.ok (1, 0))
-- the operand's side effects happen, once
#guard qrun1 (cast (tn ["short"]) (.postfix false (idx a (c 0)))) (idx a (c 0))
  matches some (.ok (10, 11))
-- §6.3.2.3p7: a pointer to an object type converted to another is the
-- same pointer: `p` points to `a[1]`
#guard qrun1 (cast (tn ["unsigned", "char"] 1) p) (c 0) matches some (.ok (4, 0))
#guard qrun1 (deref (cast (tn ["int"] 1) ps)) (c 0) matches some (.ok (5, 0))
#guard qrun1 (deref (cast (tn ["unsigned", "char"] 1) (addr (idx a (c 1))))) (c 0)
  matches some (.ok (20, 0))
-- undefined where it is not correctly aligned for the type it points to
#guard qrun1 (cast (tn ["int"] 1) (bin .add (cast (tn ["unsigned", "char"] 1) p) (c 1))) (c 0)
  matches some (.error .misaligned)
-- a pointer to a structure, through a tag in scope (§6.7.2.3p7):
-- `((struct S *)&s.x)->y[1]`
def σs : PEnv := { σp with stags := fun t => if t == "S" then some (.struct, "S") else none }
def sp : Ast.TypeName := .mk [.suRef false "S"] (.mk [[]] .none)
#guard (match qval dm σs sm.1 (idx (arw (cast sp (addr (mem s' "x"))) "y") (c 1)) with
  | .ok (.int 8, _, _) => true
  | _ => false)
-- a tag that is not in scope
#guard qty dm σp (cast sp (addr (mem s' "x"))) matches none
-- §6.3.2.3p3: the null pointer constant `0` converted to a pointer type
#guard qty dm σp (cast (tn ["int"] 1) (c 0)) matches some (.rv (.pointer _ (.int .int)))
#guard (match qval dm σp sm.1 (cast (tn ["int"] 1) (c 0)) with
  | .ok (.ptr q, _, _) => q == Pointer.null
  | _ => false)
-- §6.3.2.3p3: any integer constant expression with the value 0 is a null
-- pointer constant, which converts to the null pointer
#guard (match qval dm σp sm.1 (cast (tn ["int"] 1) (bin .sub (c 3) (c 3))) with
  | .ok (.ptr q, _, _) => q == Pointer.null
  | _ => false)
/-- The value of an expression of the fragment, in the memory of `sm`. -/
def qok (e : Ast.Expr) : Option (Int × Int) :=
  match qrun1 e (c 0) with
  | some (.ok r) => some r
  | _ => none

-- §6.3.2.3p6: a pointer to an integer, the address, as the implementation
-- defines it; `p` points to `a[1]`
#guard qty dm σp (cast (tn ["long"]) p) matches some (.rv (.int .long))
#guard qok (cast (tn ["long"]) p) == some (pbase + 4, 0)
-- the address of the null pointer is 0
#guard qok (cast (tn ["long"]) (cast (tn ["int"] 1) (c 0))) == some (0, 0)
-- undefined where the address is outside the range of the type
#guard qrun1 (cast (tn ["signed", "char"]) p) (c 0) matches some (.error .ptrToIntRange)
-- §6.3.1.2p1: to `_Bool`, 0 for a null pointer and 1 otherwise
#guard qrun1 (cast (tn ["_Bool"]) p) (c 0) matches some (.ok (1, 0))
#guard qrun1 (cast (tn ["_Bool"]) (cast (tn ["int"] 1) (c 0))) (c 0) matches some (.ok (0, 0))
-- §6.3.2.3p5: an integer to a pointer, as the implementation defines it:
-- the address is the integer; an address converted from a pointer gives
-- the pointer back, the conversion having exposed the object (TS 6010)
#guard qty dm σp (cast (tn ["int"] 1) (c 1)) matches some (.rv (.pointer _ (.int .int)))
#guard (match qval dm σp sm.1 (cast (tn ["int"] 1) (c 5)) with
  | .ok (.ptr q, _, _) => q.addr == 5 && q.prov == .empty
  | _ => false)
#guard qrun1 (deref (cast (tn ["int"] 1) (cast (tn ["long"]) p))) (c 0) matches some (.ok (20, 0))
#guard qrun1 (deref (cast (tn ["int"] 1) (bin .add (cast (tn ["long"]) p) (c 4 .long)))) (c 0)
  matches some (.ok (30, 0))
-- the same address, not exposed: the pointer points to no object, and
-- reading through it is undefined
#guard qrun1 (deref (cast (tn ["int"] 1) (c (pbase + 4).toNat .long))) (c 0) matches some (.error _)
-- not converted back to a pointer, the integer is not misaligned
#guard qok (cast (tn ["long"]) (cast (tn ["int"] 1) (bin .add (cast (tn ["long"]) p) (c 1 .long))))
  == some (pbase + 5, 0)
-- §6.3.2.2p1, §6.5.4p2: a cast to `void` is no value of the fragment, but
-- an expression statement evaluates its operand for its side effects
#guard qty dm σp (cast (tn ["void"]) (c 0)) matches none
#guard peffOk dm σp (cast (tn ["void"]) (.postfix false (idx a (c 0))))
#guard peffOk dm σp (cast (tn ["void"]) (cast (tn ["void"]) p))
-- a pointer to `void` is an object pointer of the fragment (§6.2.5p19,
-- p28), but it is not dereferenced (§6.5.3.2p4)
#guard peffOk dm σp (cast (tn ["void"]) (cast (tn ["void"] 1) p))
#guard !peffOk dm σp (cast (tn ["void"]) (deref (cast (tn ["void"] 1) p)))
/-- The value of `r` after an expression evaluated for its side effects. -/
def peffThen (e r : Ast.Expr) : Option Int :=
  match peff dm σp sm.1 e with
  | .ok m' =>
    match pval dm σp m' r with
    | .ok (.int y) => some y
    | _ => none
  | _ => none

#guard peffThen (cast (tn ["void"]) (.postfix false (idx a (c 0)))) (idx a (c 0)) == some 11
#guard peffThen (cast (tn ["void"]) (cast (tn ["void"]) (idx a (c 2)))) (idx a (c 2)) == some 30
-- the operand is converted as an lvalue: reading through a pointer to no
-- object is undefined, and so is an unsequenced modification (§6.5p2)
#guard peff dm σp sm.1 (cast (tn ["void"]) (deref (cast (tn ["int"] 1) (c 8 .long))))
  matches .error (.ub _)
#guard peff dm σp sm.1 (cast (tn ["void"])
  (bin .add (.postfix false (idx a (c 0))) (.postfix false (idx a (c 0))))) matches .error .unseq
#guard lunitOf "int f(int x) { return x; }
  int main(void) { int x = 0; (void)x; (void)(x = 2); (void)f(x); for ((void)0; x; (void)x--) ;
  return x; }" == some ["f", "main"]
-- outside the fragment: a cast to a structure. The qualifiers of the type of a cast are
-- those of no object (§6.5.4p5 and its footnote)
#guard qty dm σp (cast (.mk [.suRef false "S"] (.mk [] .none)) s') matches none
#guard qty dm σp (cast (.mk [.prim "int"] (.mk [["volatile"]] .none)) p) matches
  some (.rv (.pointer _ (.int .int)))

/-! ## `main` with parameters (§5.1.2.2.1) -/

/-- The objects of the implementation that the block items declare first (`Ast.valueDecls`), with their types, and the
other items. -/
def ownDecls : List Ast.BlockItem → List (String × CType) × List Ast.BlockItem
  | .decl l (.decl ss [⟨.mk ps (.ident x), none⟩]) :: rest =>
    match [(".scratch", .int .ullong), (".wide", .float .longDouble), (".unit", .int .ullong), (".place", .pointer {} .void)].lookup x with
    | some t => ((x, t) :: (ownDecls rest).1, (ownDecls rest).2)
    | none => ([], .decl l (.decl ss [⟨.mk ps (.ident x), none⟩]) :: rest)
  | body => ([], body)

/-- The memory with these objects, and the environment in which their names denote them. -/
def withOwn (objs : List (String × CType)) (m : Mem) (σ : PEnv) : Mem × PEnv :=
  objs.foldl (fun (m, σ) (x, t) =>
    let n := if t == .float .longDouble then 16 else 8
    match m.alloc .object n n false (List.replicate n (.byte 0 .empty)) with
    | some (m, i) => (m, σ.bind x (.obj t {} ⟨.alloc i, (m.allocs.getD i default).base⟩))
    | none => (m, σ)) (m, σ)

/-- The value `main` returns, when its body is one `return` statement,
from the call `LProg.Returns` makes: with the object for the arguments
(`argvObj`, zero bytes, §6.7.9p10) in the memory, `argc` 0 and `argv`
pointing to it (§5.1.2.2.1p2); without arguments if `main` has no
parameters. -/
def mainRet (src : String) (fst : FpStore := fun _ _ => none) : Option Int :=
  match (Mem.empty 64).alloc .object 8 8 false (List.replicate 8 (.byte 0 .empty)) with
  | some (m, i) =>
    let ap : Pointer := ⟨.alloc i, (m.allocs.getD i default).base⟩
    match (lunitIn (fun _ => default) src).bind fun r => r.1.lookup "main" with
    | some f =>
      let args : List SV := match f.params with | [] => [] | _ :: _ => [.int 0, .ptr ap]
      match lalloc dm f.σ.tags m (f.params.map (·.2)) with
      | some (m1, ps) =>
        match lstores dm f.σ (f.params.map (·.2)) ps args m1, ownDecls f.body with
        | .ok m2, (own, [.stmt _ (.return (some e))]) =>
          let (m3, σ) := withOwn own m2 (f.env (fun _ => none) (fun _ _ _ => .error .unseq) ps fst)
          match qval dm σ m3 e with
          | .ok (v, _, _) => some (retConv dm f.ret v).toInt
          | .error _ => none
        | _, _ => none
      | none => none
    | none => none
  | none => none

/-- The exit status of the core program the elaborator gives for a
source text. -/
def coreRun (src : String) : Option Int :=
  match Id.run (safecc.Front.parseFile Target.rv64 (fun _ => (none : Option String)) "main.c"
      (src ++ "\n")) with
  | .ok tu => match Elab.elabUnit Target.rv64.dataModel tu with
    | .ok (p, _) => (runProgram Target.rv64 p).toOption
    | .error _ => none
  | .error _ => none

-- `int main(int argc, char **argv)` is of the fragment, with the
-- parameter types the end-to-end theorems take
#guard lunitOf "int main(int argc, char **argv) { return argc + (argv[0] == (char *)0); }"
  == some ["main"]
#guard (lunitIn (fun _ => default) "int main(int argc, char **argv) { return argc; }").map
  (·.1.map fun x => x.2.params.map (·.2) == [.int .int, argvParamTy]) == some [true]
-- the environment provides the object for the arguments when `main` has
-- parameters, and none otherwise
#guard (lunitIn (fun _ => default) "int main(int argc, char **argv) { return argc; }").map
  (fun r => (argvObjs (r.1.lookup "main")).map (·.name)) == some [".argv"]
#guard (lunitIn (fun _ => default) "int main(void) { return 0; }").map
  (fun r => (argvObjs (r.1.lookup "main")).map (·.name)) == some []
-- §5.1.2.2.1p2: `argc` is 0 and `argv[argc]` a null pointer
#guard mainRet "int main(int argc, char **argv) { return argc + (argv[0] == (char *)0); }"
  == some 1
#guard mainRet "int main(int argc, char **argv) { return argv[argc] == (char *)0; }" == some 1
#guard mainRet "int main(void) { return 7; }" == some 7
-- the core program computes the same
#guard coreRun "int main(int argc, char **argv) { return argc + (argv[0] == (char *)0); }"
  == some 1
-- the names of the implementation are no identifiers of the fragment
#guard implName ".start" && implName ".argv" && implName "__safecc_fp_add" && !implName "main"

/-! ## Initializer lists: nested aggregates, unions and designators (§6.7.9p17–p21) -/

/-- An item of a list without designators, and one with. -/
def it (i : Ast.Init) : Ast.InitItem := .mk [] i
def ite' (e : Ast.Expr) : Ast.InitItem := .mk [] (.expr e)
def lst (its : List Ast.InitItem) : Ast.Init := .list its false
def atI (k : Nat) (i : Ast.Init) : Ast.InitItem := .mk [.index (c k)] i
def atF (f : String) (i : Ast.Init) : Ast.InitItem := .mk [.field f] i

/-- The leaves of a list for an object of type `t` of `σp`: the offset
of each and the value of its expression, in order. -/
def leavesOf (t : CType) (i : Ast.Init) : Option (List (Nat × Option Int)) :=
  (lobj dm σp.ecs σp.tags σp.bits (lok dm σp) lfuel t 0 [] i).map
    (·.filterMap fun l => if l.pk.isNone then some (l.off, caseVal dm (fun _ => none) l.e) else none)

/-- The value of `e` after the object of type `t` at `q` is initialized
with `i` (`linitI`), from the memory `sm`. -/
def initThen (t : CType) (q : Pointer) (i : Ast.Init) (e : Ast.Expr) : Option Int :=
  match linitI dm σp sm.1 t q i with
  | .ok m => match qval dm σp m e with
    | .ok (.int x, _, _) => some x
    | _ => none
  | .error _ => none

def int3 : CType := .array (.int .int) 3
def tS : CType := .composite .struct "S"
def tU : CType := .composite .union "U"

-- §6.7.9p19: a later initializer for a subobject overrides an earlier
-- one; both are leaves, in order, and a leaf without a designator goes
-- on with the subobject after the last one designated (§6.7.9p17)
#guard leavesOf int3 (lst [atI 2 (.expr (c 1)), atI 0 (.expr (c 2)), ite' (c 3), atI 0 (.expr (c 4))])
  == some [(8, some 1), (0, some 2), (4, some 3), (0, some 4)]
#guard initThen int3 arr.2.1
  (lst [atI 2 (.expr (c 1)), atI 0 (.expr (c 2)), ite' (c 3), atI 0 (.expr (c 4))]) (idx a (c 0))
  == some 4
#guard initThen int3 arr.2.1
  (lst [atI 2 (.expr (c 1)), atI 0 (.expr (c 2)), ite' (c 3), atI 0 (.expr (c 4))]) (idx a (c 1))
  == some 3
#guard initThen int3 arr.2.1
  (lst [atI 2 (.expr (c 1)), atI 0 (.expr (c 2)), ite' (c 3), atI 0 (.expr (c 4))]) (idx a (c 2))
  == some 1
-- §6.7.9p21: the elements a list does not designate get zero
#guard initThen int3 arr.2.1 (lst [atI 1 (.expr (c 9))]) (idx a (c 0)) == some 0
#guard initThen int3 arr.2.1 (lst [atI 1 (.expr (c 9))]) (idx a (c 1)) == some 9
#guard initThen int3 arr.2.1 (lst [atI 1 (.expr (c 9))]) (idx a (c 2)) == some 0

-- a structure with an array member `y` (`struct S { int x; int *q; int y[2]; }`):
-- fully braced (§6.7.9p17), with elided braces (§6.7.9p20), and with
-- designators `.m` and `.m[k]` (§6.7.9p7, p18)
#guard leavesOf tS (lst [ite' (c 1), ite' p, it (lst [ite' (c 7), ite' (c 8)])])
  == some [(0, some 1), (8, none), (16, some 7), (20, some 8)]
#guard leavesOf tS (lst [ite' (c 1), ite' p, ite' (c 7), ite' (c 8)])
  == some [(0, some 1), (8, none), (16, some 7), (20, some 8)]
#guard leavesOf tS (lst [atF "y" (.expr (c 5)), ite' (c 6)]) == some [(16, some 5), (20, some 6)]
#guard leavesOf tS (lst [ite' (c 1), .mk [.field "y", .index (c 1)] (.expr (c 5))])
  == some [(0, some 1), (20, some 5)]
#guard initThen tS sm.2.1 (lst [ite' (c 1), ite' p, ite' (c 7), ite' (c 8)]) (idx (mem s' "y") (c 1))
  == some 8
#guard initThen tS sm.2.1 (lst [ite' (c 1), .mk [.field "y", .index (c 1)] (.expr (c 5))])
  (idx (mem s' "y") (c 0)) == some 0
#guard initThen tS sm.2.1 (lst [ite' (c 1), .mk [.field "y", .index (c 1)] (.expr (c 5))])
  (idx (mem s' "y") (c 1)) == some 5
#guard initThen tS sm.2.1 (lst [atF "y" (.expr (c 5)), ite' (c 6), atF "x" (.expr (c 2))])
  (mem s' "x") == some 2
-- §6.7.9p17: a union is initialized through its first member
#guard leavesOf tU (lst [ite' (c 0x0304)]) == some [(0, some 0x0304)]
#guard initThen tU sm.2.2.2.1 (lst [ite' (c 0x0304)]) (mem u "i") == some 0x0304
#guard initThen tU sm.2.2.2.1 (lst [ite' (c 0x0304)]) (mem u "b") == some 4
-- §6.7.9p7, p17: `.m =` initializes a union through the member `m`
#guard leavesOf tU (lst [atF "b" (.expr (c 1))]) == some [(0, some 1)]
#guard leavesOf tU (lst [atF "i" (.expr (c 1))]) == some [(0, some 1)]
#guard linitIOk dm σp tU (lst [atF "b" (.expr (c 1))])
#guard initThen tU sm.2.2.2.1 (lst [atF "b" (.expr (c 0x0507))]) (mem u "b") == some 7
#guard initThen tU sm.2.2.2.1 (lst [atF "i" (.expr (c 0x0507))]) (mem u "i") == some 0x0507
-- §6.7.9p19: the same member twice, the last one counts
#guard linitIOk dm σp tU (lst [atF "b" (.expr (c 1)), atF "b" (.expr (c 2))])
#guard initThen tU sm.2.2.2.1 (lst [atF "b" (.expr (c 1)), atF "b" (.expr (c 2))]) (mem u "b")
  == some 2
-- the lists of unions in an array: each union through its own member
#guard linitIOk dm σp (.array tU 2) (lst [it (lst [atF "b" (.expr (c 1))]), ite' (c 2)])
#guard leavesOf (.array tU 2) (lst [it (lst [atF "b" (.expr (c 1))]), ite' (c 2)])
  == some [(0, some 1), (4, some 2)]
-- an initializer for another member overrides the one before (§6.7.9p19)
#guard linitIOk dm σp tU (lst [atF "b" (.expr (c 1)), atF "i" (.expr (c 2))])
#guard initThen tU sm.2.2.2.1 (lst [atF "b" (.expr (c 1)), atF "i" (.expr (c 2))]) (mem u "i")
  == some 2
#guard linitIOk dm σp tU (lst [ite' (c 1), atF "b" (.expr (c 2))])
#guard initThen tU sm.2.2.2.1 (lst [ite' (c 1), atF "b" (.expr (c 2))]) (mem u "b") == some 2
-- not of the fragment: two initializers for a union (§6.7.9p2), a designator of a member
-- that is not there, `[k]` for a structure, `.m` for an array, an empty
-- list for a subobject (§6.7.9p1)
#guard leavesOf tU (lst [ite' (c 1), ite' (c 2)]) == none
#guard leavesOf tU (lst [atF "b" (.expr (c 1)), ite' (c 2)]) == none
#guard leavesOf tU (lst [atF "z" (.expr (c 1))]) == none
#guard leavesOf tS (lst [atF "z" (.expr (c 1))]) == none
#guard leavesOf tS (lst [atI 0 (.expr (c 1))]) == none
#guard leavesOf int3 (lst [atF "x" (.expr (c 1))]) == none
#guard leavesOf tS (lst [ite' (c 1), ite' p, it (lst [])]) == none

-- arrays of arrays, fully braced, with elided braces, and with
-- designators that make an inner list's subobject the current one
#guard lstmtOk dm σp (.compound [.decl 1 (.decl [.prim "int"]
  [⟨.mk [] (.array (.array (.ident "b") [] (some (c 3))) [] (some (c 2))),
    some (lst [it (lst [ite' (c 1), ite' (c 2)]), it (lst [ite' (c 3)])])⟩])])
#guard leavesOf (.array int3 2) (lst [it (lst [ite' (c 1), ite' (c 2)]), it (lst [ite' (c 3)])])
  == some [(0, some 1), (4, some 2), (12, some 3)]
#guard leavesOf (.array int3 2) (lst [ite' (c 1), ite' (c 2), ite' (c 3), ite' (c 4)])
  == some [(0, some 1), (4, some 2), (8, some 3), (12, some 4)]
#guard leavesOf (.array int3 2) (lst [.mk [.index (c 1), .index (c 1)] (.expr (c 5)), ite' (c 6)])
  == some [(16, some 5), (20, some 6)]
#guard leavesOf (.array int3 2) (lst [ite' (c 1), ite' (c 2), ite' (c 3), ite' (c 4), ite' (c 5),
  ite' (c 6), ite' (c 7)]) == none
-- arrays of structures (`struct T { char c; int i; long *q; }`)
#guard lstmtOk dm σT (.compound [.decl 1 (.decl [.suRef false "T"]
  [⟨.mk [] (.array (.ident "x") [] (some (c 2))),
    some (lst [it (lst [ite' (c 1), ite' (c 2)]), ite' (c 3)])⟩])])

-- `int b[2][3] = {{1, 2}, [1] = {3}};` in a block of a function
#guard lunitOf "int main(void) { int b[2][3] = {{1, 2}, [1] = {3}}; return b[1][0] - 3; }"
  == some ["main"]
-- and at file scope, where a later initializer overrides an earlier one,
-- in the items of the start-up too (§6.7.9p19)
#guard lobjsOf "int b[2][3] = {{1, 2}, [1] = {3}}; int main(void) { return b[1][0] - 3; }"
  == some [("b", true)]
#guard lobjsOf "int b[2][2] = {1, 2, 3}; int main(void) { return b[1][0] - 3; }"
  == some [("b", true)]
#guard initOf "int b[3] = {[2] = 1, [0] = 2, 3, [0] = 4}; int main(void) { return b[0] - 4; }"
  == some [(8, 1), (0, 2), (4, 3), (0, 4)]
#guard lobjsOf "int b[3] = {[2] = 1, [0] = 2, 3, [0] = 4}; int main(void) { return b[0] - 4; }"
  == some [("b", true)]

/-- A block with lists for nested aggregates, a union and designators is
an execution of the fragment: `int b[2][2] = {1, [1][1] = 2};` stores
zero in the scalars it leaves out, then its leaves. -/
example : ∃ m', LRun dm σp sm.1 (.compound [.decl 1 (.decl [.prim "int"]
    [⟨.mk [] (.array (.array (.ident "b") [] (some (c 2))) [] (some (c 2))),
      some (lst [ite' (c 1), .mk [.index (c 1), .index (c 1)] (.expr (c 2))])⟩])]) none
    (.ok .normal m') :=
  ⟨_, lrun <| .block rfl <| lruni <| .declI rfl rfl (lruni .nil)⟩


/-! ## Reaching the `}` of a function (§6.9.1p12, §5.1.2.2.3p1) -/

/-- `int main(void) {}`. -/
def mainEmpty : LFun := { σ := σp, ret := .int .int, params := [], body := [], frame := 0 }

/-- A call of `main` that reaches the `}` that ends it returns 0
(§5.1.2.2.3p1). -/
example : (LProg.ofList [("main", mainEmpty)] 0).Returns dm default (Mem.empty 64) (.int 0)
    (Mem.empty 64) := by
  refine ⟨0, fun _ _ _ => .error .unseq, mainEmpty, ⟨?_, rfl, ?_⟩⟩
  · intro _ _ _ _ h; cases h
  exact ⟨Nat.le_refl _, _, [], _, _, rfl, rfl,
    .inr (.inr ⟨by simp [mainEmpty], .run (.block rfl (.run .nil (.pass fun _ _ h => nomatch h)))
      (.pass fun _ _ h => nomatch h)⟩), rfl⟩

-- only `main` returns 0 there; another function returns no value, whose
-- use is undefined (§6.9.1p12): a call of it that returns a value ends
-- with `return`
example (call : String → List SV → Mem → Except Err (Option SV × Mem)) (f : LFun) (vs : List SV)
    (m m' : Mem) (v : SV) (h : LCall dm (LProg.ofList [] 0) call "f" f vs m (some v) m') :
    ∃ ps m2 m3, LRun dm (f.env (LProg.ofList [] 0).sigs call ps) m2 (.compound f.body) none
      (.jump (.ret (some (f.ret, v))) m3) := by
  obtain ⟨-, -, ps, m2, m3, -, -, ⟨w, hw, -, hr⟩ | ⟨he, -⟩ | ⟨he, -⟩, -⟩ := h
  · cases hw; exact ⟨ps, m2, m3, hr⟩
  · cases he
  · simp at he
-- the core program returns 0 there too, with or without parameters
#guard lunitOf "int main(void) { int x = 1; }" == some ["main"]
#guard coreRun "int main(void) { int x = 1; }" == some 0
#guard coreRun "int main(int argc, char **argv) { if (argc) return 3; }" == some 0

/-! ## Parameters declared as arrays (§6.7.6.3p7) -/

/-- The types of the parameters of the functions `lunit` reads. -/
def paramTys (src : String) : Option (List (List CType)) :=
  (lunitIn (fun _ => default) src).map (·.1.map fun x => x.2.params.map (·.2))

-- `char *argv[]` is adjusted to `char **` (§5.1.2.2.1p1)
#guard paramTys "int main(int argc, char *argv[]) { return argc; }" ==
  some [[.int .int, argvParamTy]]
#guard mainRet "int main(int argc, char *argv[]) { return argv[argc] == (char *)0; }" == some 1
#guard coreRun "int main(int argc, char *argv[]) { return argv[argc] == (char *)0; }" == some 1
-- without a size or of a size, of elements of an integer or pointer type,
-- `const` or not
#guard paramTys "int f(int a[], const int b[10], int *c[3]) { return a[0] + b[1] + *c[2]; }
  int main(void) { return 0; }" ==
  some [[.pointer {} (.int .int), .pointer { const := true } (.int .int),
    .pointer {} (.pointer {} (.int .int))], []]
-- the parameter is a pointer object, which may be modified
#guard lunitOf "int f(int a[]) { a = a + 1; return *a; }
  int main(void) { int x[2] = {4, 5}; return f(x); }" == some ["f", "main"]
#guard coreRun "int f(int a[]) { a = a + 1; return *a; }
  int main(void) { int x[2] = {4, 5}; return f(x); }" == some 5
-- arrays of arrays: the parameter is a pointer to the element type, an
-- array (§6.7.6.3p7), whatever the size of the outermost array, or none
#guard paramTys "int f(int a[2][3], const int b[][4][5]) { return 0; } int main(void) { return 0; }" ==
  some [[.pointer {} (.array (.int .int) 3),
    .pointer { const := true } (.array (.array (.int .int) 5) 4)], []]
#guard lunitOf "int f(int a[2][3]) { return a[1][2] + a[0][1]; }
  int main(void) { int x[2][3] = {{1, 2, 3}, {4, 5, 6}}; return f(x); }" == some ["f", "main"]
#guard coreRun "int f(int a[2][3]) { return a[1][2] + a[0][1]; }
  int main(void) { int x[2][3] = {{1, 2, 3}, {4, 5, 6}}; return f(x); }" == some 8
#guard lunitOf "enum { N = 2 }; void g(int a[N][N]) { a[1][0] = 7; }
  int main(void) { int x[N][N] = {0}; g(x); return x[1][0]; }" == some ["g", "main"]
#guard coreRun "enum { N = 2 }; void g(int a[N][N]) { a[1][0] = 7; }
  int main(void) { int x[N][N] = {0}; g(x); return x[1][0]; }" == some 7
-- `static` in the outermost array declarator (§6.7.6.2p1, §6.7.6.3p7):
-- the same type
#guard paramTys "int f(int a[static 2], int b[static 1][2]) { return 0; } int main(void) { return 0; }" ==
  some [[.pointer {} (.int .int), .pointer {} (.array (.int .int) 2)], []]
#guard coreRun "int f(int a[static 2]) { return a[1]; }
  int main(void) { int x[2] = {3, 4}; return f(x); }" == some 4
-- outside the fragment: a size that is not greater than zero (§6.7.6.2p1),
-- `static` in an inner declarator
-- (§6.7.6.2p1), and an inner array without a size (§6.7.6.2p1)
#guard paramTys "int f(int a[0]) { return 0; } int main(void) { return 0; }" == none
#guard paramTys "int f(int a[2][static 3]) { return 0; } int main(void) { return 0; }" == none
#guard paramTys "int f(int a[2][]) { return 0; } int main(void) { return 0; }" == none
#guard paramTys "int f(int a[2][0]) { return 0; } int main(void) { return 0; }" == none
-- an array of structures, which have to be complete: a constraint (§6.7.6.2p1) that the implementation checks
#guard paramTys "struct S { int x; }; int f(struct S a[]) { return 0; } int main(void) { return 0; }"
  == some [[.pointer {} (.composite .struct "S")], []]
#guard coreRun "struct S; int f(struct S a[]) { return 0; } int main(void) { return 0; }" == none
#guard coreRun "struct S { int x; }; int f(struct S a[]) { return 0; } int main(void) { return 0; }" == some 0

/-! ## Null pointer constants converted implicitly (§6.3.2.3p3) -/

-- §6.6p6: the integer constant expressions with the value 0
#guard nullConst dm σp (c 0) && nullConst dm σp (bin .sub (c 3) (c 3)) &&
  nullConst dm σp (cast (tn ["unsigned", "char"]) (c 256)) &&
  nullConst dm σp (.cond (c 1) (c 0) (c 2)) && nullConst dm σp (bin .land (c 0) (c 1))
-- not one: another value, an object, an undefined evaluation (§6.6p4), a
-- comma (§6.6p3), a cast to a pointer type
#guard !nullConst dm σp (c 1) && !nullConst dm σp (bin .sub (idx a (c 0)) (idx a (c 0))) &&
  !nullConst dm σp (bin .div (c 0) (c 0)) && !nullConst dm σp (.comma (c 1) (c 0)) &&
  !nullConst dm σp (cast (tn ["int"] 1) (c 0))
-- §6.5.16.1p1: assigned to a pointer, the null pointer (§6.3.2.3p3)
#guard qty dm σp (asn p (c 0)) matches some (.rv (.pointer _ (.int .int)))
#guard qty dm σp (asn p (bin .sub (c 3) (c 3))) matches some (.rv (.pointer _ (.int .int)))
#guard (match qval dm σp sm.1 (.comma (asn p (bin .mul (c 0) (c 7))) p) with
  | .ok (.ptr q, _, _) => q == Pointer.null
  | _ => false)
-- an integer that is not a null pointer constant is not (§6.5.16.1p1)
#guard qty dm σp (asn p (c 1)) matches none
#guard qty dm σp (asn p (bin .sub (idx a (c 0)) (idx a (c 0)))) matches none
-- §6.5.9p2, p5: `==` and `!=` with a pointer, in either order
#guard qty dm σp (bin .eq p (c 0)) matches some (.rv (.int .int))
#guard qrun1 (bin .eq p (c 0)) (c 0) matches some (.ok (0, 0))
#guard qrun1 (bin .ne (bin .sub (c 1) (c 1)) p) (c 0) matches some (.ok (1, 0))
#guard qrun1 (.comma (asn p (c 0)) (bin .eq (c 0) p)) (c 0) matches some (.ok (1, 0))
-- not `<` (§6.5.8p2), nor another integer (§6.5.9p2)
#guard qty dm σp (bin .lt p (c 0)) matches none
#guard qty dm σp (bin .eq p (c 2)) matches none
-- undefined: the null pointer does not point to an object (§6.5.3.2p4)
#guard qrun1 (.comma (asn p (c 0)) (deref p)) (c 0) matches some (.error _)
-- §6.5.2.2p7: an argument for a pointer parameter
#guard qty dm σf (call "at" [c 0]) matches some (.rv (.pointer _ (.int .int)))
#guard qty dm σf (call "at" [c 1]) matches none
#guard qrunF (bin .eq (call "at" [bin .sub (c 2) (c 2)]) (c 0)) matches some (.ok 1)

-- end to end: initializers in a block and at file scope (§6.7.9p11),
-- `return` (§6.8.6.4p3), arguments (§6.5.2.2p7), assignments and
-- comparisons
#guard lunitOf "int main(void) { int *p = 0; return p == 0; }" == some ["main"]
#guard mainRet "int main(void) { return ((int *)0 != 0) + (0 == (int *)(1 - 1)); }" == some 1
#guard coreRun "int main(void) { int *p = 3 - 3; return (p != 0) + (0 == p); }" == some 1
#guard lobjsOf "int *p = 0; int main(void) { return p == 0; }" == some [("p", true)]
#guard coreRun "int *p = 0; int main(void) { return p == 0; }" == some 1
#guard lunitOf "int *f(void) { return 0; } int g(int *p) { return p == 0; }
  int main(void) { int x = 1; int *q = &x; q = (unsigned char)256; return g(0) + g(q) + (f() == 0); }"
  == some ["f", "g", "main"]
#guard coreRun "int *f(void) { return 0; } int g(int *p) { return p == 0; }
  int main(void) { int x = 1; int *q = &x; q = (unsigned char)256; return g(0) + g(q) + (f() == 0); }"
  == some 3
-- not: an integer other than a null pointer constant (§6.5.16.1p1)
#guard lunitOf "int main(void) { int *p = 1; return 0; }" == none
#guard lunitOf "int main(void) { int x = 0; int *p = x; return 0; }" == none
#guard lunitOf "int *f(void) { return 2; } int main(void) { return 0; }" == none
#guard lunitOf "int g(int *p) { return 0; } int main(void) { return g(1); }" == none
#guard lunitOf "int main(void) { int *p = 0; return p < 0; }" == none
-- undefined: the null pointer dereferenced (§6.5.3.2p4)
#guard mainRet "int main(void) { return *(int *)0; }" == none

/-! ## A cast to `void` as the left operand of a comma (§6.5.17p2, §6.3.2.2p1) -/

def tvoid : Ast.TypeName := tn ["void"]
#guard qty dm σp (.comma (cast tvoid (idx a (c 0))) (idx a (c 1))) matches some (.rv (.int .int))
-- the operand is evaluated for its side effects, then the right operand
#guard qrun1 (.comma (cast tvoid (asn (idx a (c 0)) (c 5))) (idx a (c 0))) (c 0)
  matches some (.ok (5, 0))
#guard qrun1 (.comma (cast tvoid (.postfix false p)) (deref p)) (c 0) matches some (.ok (30, 0))
-- not: a void expression as the right operand or as an operand of `+`
-- (§6.3.2.2p1), a cast to `void` of an operand outside the fragment
#guard qty dm σp (.comma (c 1) (cast tvoid (c 0))) matches none
#guard qty dm σp (bin .add (cast tvoid (c 1)) (c 0)) matches none
#guard qty dm σp (.comma (cast tvoid (.ident "nope")) (c 0)) matches none
-- undefined: the evaluation of the operand (§6.5.5p5)
#guard qrun1 (.comma (cast tvoid (bin .div (idx a (c 0)) (c 0))) (c 0)) (c 0) matches some (.error _)
-- end to end
#guard mainRet "int main(void) { return ((void)2, 5); }" == some 5
#guard lunitOf "int main(void) { int x = 1; return ((void)(x = 3), x) - 3; }" == some ["main"]
#guard coreRun "int main(void) { int x = 1; return ((void)(x = 3), x); }" == some 3
#guard lunitOf "int main(void) { int x = 1; return (x, (void)x); }" == none
/-! ## String literals for arrays of characters (§6.7.9p14) -/

/-- A string literal of the kind `k` with the elements `vs`. -/
def str (k : IntKind) (vs : List Nat) : Ast.Expr := .string (.str k vs)

/-- The leaves of an initializer for an object of type `t` of `σp`: the
offset of each and the character it stores, if any. -/
def charsOf (E : TypeEnv) (t : CType) (i : Ast.Init) : Option (List (Nat × Option Int)) :=
  (lobj dm σp.ecs E [] (lok dm σp) lfuel t 0 [] i).map (·.map fun l => (l.off, l.cv))

def char5 : CType := .array (.int .char) 5

-- the characters, and the null character if there is room (§6.7.9p14);
-- the elements after it get zero (§6.7.9p21)
#guard charsOf [] char5 (lst [ite' (str .char [97, 98])])
  == some [(0, some 97), (1, some 98), (2, some 0)]
#guard charsOf [] (.array (.int .char) 2) (lst [ite' (str .char [97, 98])])
  == some [(0, some 97), (1, some 98)]
#guard charsOf [] (.array (.int .uchar) 3) (lst [ite' (.paren (str .char [255]))])
  == some [(0, some 255), (1, some 0)]
-- a literal without braces is read as in braces
#guard match unbraceAt char5 (.expr (str .char [97])) with
  | .list [.mk [] (.expr (.string _))] false => true
  | _ => false
#guard match unbraceAt char5 (.expr (c 1)) with
  | .expr _ => true
  | _ => false
-- a wide string literal for an array of `int` (`wchar_t` on RISC-V)
#guard charsOf [] int3 (lst [ite' (str .int [0x263A])]) == some [(0, some 0x263A), (4, some 0)]
-- strings for the elements of an array of arrays, with and without braces
#guard charsOf [] (.array (.array (.int .char) 3) 2)
    (lst [ite' (str .char [97, 98]), it (lst [ite' (str .char [99])])])
  == some [(0, some 97), (1, some 98), (2, some 0), (3, some 99), (4, some 0)]
-- not of the fragment: a literal longer than the array (§6.7.9p2), a
-- character string literal for an array of `int` or of `_Bool`, a wide
-- one for an array of `char` (§6.7.9p14, p15), and a literal for a scalar
#guard charsOf [] (.array (.int .char) 1) (lst [ite' (str .char [97, 98])]) == none
#guard charsOf [] int3 (lst [ite' (str .char [97])]) == none
#guard charsOf [] (.array (.int .bool) 3) (lst [ite' (str .char [1])]) == none
#guard charsOf [] char5 (lst [ite' (str .int [97])]) == none
#guard charsOf [] (.int .int) (.expr (str .char [97])) == none

/-- `struct N { char n[4]; int x; }`, laid out as on LP64. -/
def tagsN : TypeEnv :=
  (TypeEnv.define dm [] { kind := .struct, tag := "N", members :=
    [⟨"n", .array (.int .char) 4⟩, ⟨"x", .int .int⟩] }).getD []

-- a member initialized by a string literal: `struct N v = { "abc", 1 };`
#guard charsOf tagsN (.composite .struct "N") (lst [ite' (str .char [97, 98, 99]), ite' (c 1)])
  == some [(0, some 97), (1, some 98), (2, some 99), (3, some 0), (4, none)]
#guard charsOf tagsN (.composite .struct "N") (lst [atF "x" (.expr (c 1)), atF "n" (.expr (str .char [97]))])
  == some [(4, none), (0, some 97), (1, some 0)]
#guard charsOf tagsN (.composite .struct "N") (lst [it (lst [ite' (str .char [97])])])
  == some [(0, some 97), (1, some 0)]

-- in a block, and at file scope, where the start-up stores the characters
#guard lunitOf "int main(void) { char s[5] = \"ab\"; return s[1] - 98 + s[2] + s[4]; }"
  == some ["main"]
#guard coreRun "int main(void) { char s[5] = \"ab\"; return s[1] - 98 + s[2] + s[4]; }"
  == some 0
#guard lunitOf "int main(void) { char s[2] = \"ab\"; return s[1] - 98; }" == some ["main"]
#guard lunitOf "int main(void) { char s[3] = {\"ab\"}; return s[1] - 98; }" == some ["main"]
#guard lunitOf "int main(void) { char s[2][3] = { \"ab\", \"c\" }; return s[1][0] - 99; }"
  == some ["main"]
#guard lunitOf "int main(void) { int w[2] = L\"a\"; return w[0] - 97; }" == some ["main"]
#guard lunitOf "int main(void) { char s[1] = \"ab\"; return 0; }" == none
#guard lunitOf "int main(void) { int s[3] = \"ab\"; return 0; }" == none
#guard lobjsOf "char s[5] = \"ab\"; int main(void) { return s[1] - 98; }" ==
  some [(".lit.97.98", true), ("s", true)]
#guard initOf "char s[5] = \"ab\"; int main(void) { return s[1] - 98; }"
  == some [(0, 97), (1, 98), (2, 0)]

/-- A block with `char s[4] = "ab";` is an execution of the fragment: it
stores zero in `s[3]`, then the characters and the null character. -/
example : ∃ m', LRun dm σp sm.1 (.compound [.decl 1 (.decl [.prim "char"]
    [⟨.mk [] (.array (.ident "s") [] (some (c 4))), some (.expr (str .char [97, 98]))⟩])]) none
    (.ok .normal m') :=
  ⟨_, lrun <| .block rfl <| lruni <| .declI rfl rfl (lruni .nil)⟩


/-! ## Arrays of unknown size, completed by their initializers -/

-- in a block, an array of unknown size has the elements up to the last
-- its initializer initializes (§6.7.6.2p4, §6.7.9p22)
#guard lunitOf "int main(void) { int a[] = {1, 2, 3}; return a[2] - 3; }" == some ["main"]
#guard lunitOf "int main(void) { int a[] = {[4] = 1}; return a[4] - 1 + a[0]; }"
  == some ["main"]
#guard lunitOf "int main(void) { char s[] = \"ab\"; return s[1] - 98 + s[2]; }"
  == some ["main"]
#guard lunitOf "int main(void) { int m[][2] = {{1, 2}, {3, 4}, {5}}; return m[2][0] - 5 + m[2][1]; }"
  == some ["main"]
#guard lunitOf "int main(void) { int a[] = {1, [5] = 2, 3}; return a[6] - 3; }" == some ["main"]
#guard lunitOf "int main(void) { int a[] = {1, 2}; int *p = a; return p[1] - 2; }"
  == some ["main"]
#guard coreRun "int main(void) { int a[] = {[4] = 1}; return a[4] - 1 + a[0]; }" == some 0
#guard coreRun "int main(void) { int m[][2] = {{1, 2}, {3, 4}, {5}}; return m[2][0] - 5 + m[2][1]; }"
  == some 0
-- without an initializer, the type stays incomplete (§6.7p7)
#guard lunitOf "int main(void) { int a[]; return 0; }" == none

-- the sizes: 3 for `{1, 2, 3}`, 5 for `{[4] = 1}`, 3 for `"ab"`, and 3
-- rows of two for `{{1, 2}, {3, 4}, {5}}`, 2 for `{1, 2, 3}` (§6.7.9p20)
example : blockTys dm σp [.decl 1 (.decl [.prim "int"]
    [⟨.mk [] (.array (.ident "a") [] none), some (lst [it (.expr (c 1)), it (.expr (c 2)),
      it (.expr (c 3))])⟩])] = [.array (.int .int) 3] := by decide
example : blockTys dm σp [.decl 1 (.decl [.prim "char"]
    [⟨.mk [] (.array (.ident "s") [] none), some (.expr (str .char [97, 98]))⟩])] =
    [.array (.int .char) 3] := by decide

/-- A block with `char s[] = "ab";` is an execution of the fragment: `s`
has three elements, the characters and the null character. -/
example : ∃ m', LRun dm σp sm.1 (.compound [.decl 1 (.decl [.prim "char"]
    [⟨.mk [] (.array (.ident "s") [] none), some (.expr (str .char [97, 98]))⟩])]) none
    (.ok .normal m') :=
  ⟨_, lrun <| .block rfl <| lruni <| .declI rfl rfl (lruni .nil)⟩

/-! ## Structure and union types at file scope -/

-- a structure with an array member and a union, defined with their
-- objects, initialized by lists (§6.7.2.1, §6.7.9p17, p20)
#guard lunitOf "struct P { int x; int y[2]; } p = { 1, { 2, 3 } };
  union U { int i; char c; } u = { 5 }; int main(void) { return p.y[1] + u.i; }" == some ["main"]
#guard lobjsOf "struct P { int x; int y[2]; } p = { 1, { 2, 3 } };
  union U { int i; char c; } u = { 5 }; int main(void) { return p.y[1] + u.i; }"
  == some [("p", true), ("u", true)]
-- the type first, then objects of it, by its tag (§6.7.2.3p7)
#guard lobjsOf "struct P { int x; int y[2]; }; struct P p = { 1, { 2, 3 } }; struct P q;
  int main(void) { return p.y[1] - 3 + q.x; }" == some [("p", true), ("q", false)]
-- an array of structures, and a structure with a member of structure type
#guard lobjsOf "struct P { int x; long y; }; struct P a[2] = { { 1, 2 }, { 3, 4 } };
  struct Q { struct P p; char c; } q = { { 5, 6 }, 7 };
  int main(void) { return a[1].x + q.p.x - 8; }" == some [("a", true), ("q", true)]
-- `const` objects of structure type, and a pointer to one in an initializer
#guard lobjsOf "struct P { int x; int y; }; const struct P c = { 1, 2 }; const struct P *pc = &c;
  int main(void) { return pc->y - 2; }" == some [("c", true), ("pc", true)]
-- a type defined after a function is in scope after its definition
-- (§6.2.1p4, p7), for the declarations and functions after it
#guard lunitOf "int f(void) { return 0; } struct P { int x; } p = { 1 };
  int main(void) { return p.x - 1; }" == some ["f", "main"]
#guard lunitOf "int f(void); struct P { int x; int y; };
  int g(struct P *q) { return q->y; } struct Q { struct P p; long z; };
  int main(void) { struct Q v; v.p.y = 2; v.z = 1; return g(&v.p) - 2 + f(); }
  int f(void) { struct P w; w.x = 0; return w.x; }" == some ["g", "main", "f"]
-- but not before it: a function defined before the tag does not see it
#guard lunitOf "int f(void) { struct P v; v.x = 1; return v.x; } struct P { int x; };
  int main(void) { return f() - 1; }" == none
#guard lunitOf "int f(struct P *q); struct P { int x; };
  int main(void) { return 0; }" == none
-- an initializer of structure type that is an expression is no constant
-- expression (§6.6p7, §6.7.9p4)
#guard lobjsOf "struct P { int x; }; struct P p = { 1 }; struct P q = p;
  int main(void) { return q.x - 1; }" == none
-- a tag defined twice at file scope (§6.7.2.3p1)
#guard lobjsOf "struct P { int x; }; struct P { int x; }; int main(void) { return 0; }" == none

-- the items of the constant initializers: `p`'s members at their offsets
-- (§6.7.2.1p15), and the first member of `u` (§6.7.9p17)
#guard initOf "struct P { int x; int y[2]; } p = { 1, { 2, 3 } };
  union U { int i; char c; } u = { 5 }; int main(void) { return p.y[1] + u.i; }"
  == some [(0, 1), (4, 2), (8, 3)]
#guard initOf "union U { int i; char c; } u = { 5 }; int main(void) { return u.i - 5; }"
  == some [(0, 5)]
#guard initOf "struct P { char c; long y; }; struct P a[2] = { { 1, 2 }, { 3, 4 } };
  int main(void) { return 0; }" == some [(0, 1), (8, 2), (16, 3), (24, 4)]

-- with designators of union members and string literals (§6.7.9p7, p14)
#guard lobjsOf "union U { int i; char c; } u = { .c = 7 };
  struct S { char s[4]; int n; } t = { \"ab\", 2 };
  int main(void) { return u.c - 7 + t.n - 2; }" ==
  some [(".lit.97.98", true), ("u", true), ("t", true)]
-- the string's characters and its null character; the rest of `s` stays
-- zero (§6.7.9p10, p21)
#guard initOf "struct S { char s[4]; int n; } t = { \"ab\", 2 }; int main(void) { return 0; }"
  == some [(0, 97), (1, 98), (2, 0), (4, 2)]


/-! ### Functions that return `void`, and the value of a call that reaches `}` -/

/-- `σf` with the functions `void clr(void)`, which returns no value, and
`int nov(void)`, which reaches its `}`: their calls have no value
(§6.5.2.2p5, §6.9.1p12). -/
def σv : PEnv :=
  { σf with
    ids := fun y =>
      if y == "clr" then some (.fn "clr" .void [] false)
      else if y == "nov" then some (.fn "nov" (.int .int) [] false)
      else σf.ids y
    call := fun g vs m => match g, vs with
      | "clr", [] => .ok (none, m)
      | "nov", [] => .ok (none, m)
      | g, vs => σf.call g vs m }

-- a call of a `void` function is no value of the fragment (§6.5.2.2p5),
-- but may be evaluated for its side effects (§6.8.3p2), cast to `void`
-- or not (§6.3.2.2p1)
#guard (qty dm σv (call "clr" [])).isNone
#guard peffOk dm σv (call "clr" [])
#guard peffOk dm σv (cast (tn ["void"]) (call "clr" []))
#guard peff dm σv sm.1 (call "clr" []) matches .ok _
#guard peff dm σv sm.1 (cast (tn ["void"]) (call "clr" [])) matches .ok _
-- with arguments that may be passed to its parameters (§6.5.2.2p2)
#guard !peffOk dm σv (call "clr" [c 1])
#guard !peffOk dm σv (bin .add (call "clr" []) (c 1))
-- the value of a call of a function that reaches its `}` is undefined
-- where it is used (§6.9.1p12), and the call is defined where it is not
#guard qrunF (bin .add (call "add" [c 1, c 2]) (c 1)) matches some (.ok 4)
#guard (match qval dm σv sm.1 (bin .add (call "nov" []) (c 1)) with
  | .error (.ub .missingReturn) => true
  | _ => false)
#guard (match qval dm σv sm.1 (call "nov" []) with
  | .error (.ub .missingReturn) => true
  | _ => false)
#guard peff dm σv sm.1 (call "nov" []) matches .ok _
#guard peff dm σv sm.1 (cast (tn ["void"]) (call "nov" [])) matches .ok _

-- definitions and prototypes of functions that return `void`, with
-- `return;` and reaching `}` (§6.8.6.4p1, §6.9.1p12), called for their
-- side effects
#guard lunitOf "void set(int *p, int v) { if (v < 0) return; *p = v; }
  int main(void) { int x = 0; set(&x, 3); (void)set(&x, -1); return x - 3; }"
  == some ["set", "main"]
#guard coreRun "void set(int *p, int v) { if (v < 0) return; *p = v; }
  int main(void) { int x = 0; set(&x, 3); (void)set(&x, -1); return x - 3; }" == some 0
#guard lunitOf "void inc(int *p); void inc(int *);
  int main(void) { int x = 1; inc(&x); for (inc(&x); x < 5; inc(&x)) ; return x - 5; }
  void inc(int *p) { ++*p; }" == some ["main", "inc"]
#guard coreRun "void inc(int *p); void inc(int *);
  int main(void) { int x = 1; inc(&x); for (inc(&x); x < 5; inc(&x)) ; return x - 5; }
  void inc(int *p) { ++*p; }" == some 0
#guard lunitOf "void nop(void) { } int main(void) { nop(); return 0; }" == some ["nop", "main"]
-- a function other than `main` that reaches its `}`, whose value the
-- caller does not use (§6.9.1p12)
#guard lunitOf "int g(int *p) { *p = 7; } int main(void) { int x = 0; g(&x); (void)g(&x);
  return x - 7; }" == some ["g", "main"]
#guard coreRun "int g(int *p) { *p = 7; } int main(void) { int x = 0; g(&x); (void)g(&x);
  return x - 7; }" == some 0
-- constraint violations (§6.8.6.4p1, §6.3.2.2p1): `return` with an
-- expression in a function that returns `void`, a `void` value used
#guard lunitOf "void f(void) { return 1; } int main(void) { f(); return 0; }" == none
#guard lunitOf "void f(void) { } int main(void) { return f(); }" == none
#guard lunitOf "void f(void) { } int main(void) { int x = f(); return 0; }" == none
#guard lunitOf "void f(void) { } int main(void) { if (f()) return 1; return 0; }" == none

-- a call of a function that returns `void`, or that reaches its `}`, as
-- the left operand of a comma operator, cast to `void` or not: a void
-- expression (§6.5.17p2, §6.3.2.2p1), whose value, if any, is discarded
#guard (qty dm σv (.comma (call "clr" []) (c 1))).isSome
#guard (qty dm σv (.comma (cast (tn ["void"]) (call "clr" [])) (c 1))).isSome
#guard (match qval dm σv sm.1 (.comma (call "clr" []) (c 1)) with
  | .ok (.int 1, _, _) => true
  | _ => false)
#guard (match qval dm σv sm.1 (.comma (cast (tn ["void"]) (call "nov" [])) (c 2)) with
  | .ok (.int 2, _, _) => true
  | _ => false)
#guard (match qval dm σv sm.1 (.comma (call "nov" []) (c 2)) with
  | .ok (.int 2, _, _) => true
  | _ => false)
-- not: a `void` value as the right operand (§6.3.2.2p1), arguments that
-- may not be passed (§6.5.2.2p2), a cast of a `void` value to `int`
-- (§6.5.4p2)
#guard (qty dm σv (.comma (c 1) (call "clr" []))).isNone
#guard (qty dm σv (.comma (call "clr" [c 1]) (c 1))).isNone
#guard (qty dm σv (.comma (cast (tn ["int"]) (call "clr" [])) (c 1))).isNone
-- in programs
#guard lunitOf "void set(int *p, int v) { *p = v; }
  int main(void) { int x = 0; int y = (set(&x, 3), x + 1); (void)set(&x, 1), y = y + x;
  return y - 5; }" == some ["set", "main"]
#guard coreRun "void set(int *p, int v) { *p = v; }
  int main(void) { int x = 0; int y = (set(&x, 3), x + 1); (void)set(&x, 1), y = y + x;
  return y - 5; }" == some 0
#guard lunitOf "int g(int *p) { *p = 7; } int main(void) { int x = 0; return (g(&x), x - 7); }"
  == some ["g", "main"]
#guard coreRun "int g(int *p) { *p = 7; } int main(void) { int x = 0; return (g(&x), x - 7); }"
  == some 0
#guard lunitOf "void f(void) { } int main(void) { return (0, f()); }" == none

/-! ## Pointers to `void` and the conditional operator on pointers -/

-- a pointer to `void` converted to and from a pointer to an object type
-- by assignment and by passing an argument (§6.5.16.1p1, §6.5.2.2p7), and
-- compared with one by `==` and `!=` (§6.5.9p2)
#guard lunitOf "int main(void) { int x = 3; void *p; int *q; p = &x; q = p; return *q - 3; }"
  == some ["main"]
#guard lunitOf "int g(int *p) { return *p; }
  int main(void) { int x = 0; void *v; v = &x; return g(v); }" == some ["g", "main"]
#guard lunitOf "int main(void) { int x; void *p; p = &x; return !(p == &x) + (p != &x); }"
  == some ["main"]
#guard lunitOf "int main(void) { int x; const int *q; void *p; p = &x; q = p; return 0; }"
  == some ["main"]
-- `(void *)0` is a null pointer constant (§6.3.2.3p3)
#guard lunitOf "int main(void) { int *q; q = (void *)0; return q != 0; }" == some ["main"]
-- a pointer to `void` is not moved, subscripted or dereferenced (§6.5.6p2,
-- §6.5.2.1p1, §6.5.3.2p4), nor compared by a relational operator with a
-- pointer to an object type (§6.5.8p2)
#guard lunitOf "int main(void) { int x; void *p; p = &x; p = p + 1; return 0; }" == none
#guard lunitOf "int main(void) { int x; void *p; p = &x; p++; return 0; }" == none
#guard lunitOf "int main(void) { int x; void *p; p = &x; return p[0]; }" == none
#guard lunitOf "int main(void) { int x; void *p; p = &x; *p; return 0; }" == none
#guard lunitOf "int main(void) { int x; void *p; p = &x; return p < &x; }" == none
-- a conversion does not drop the `const` of what is pointed to (§6.5.16.1p1)
#guard lunitOf "int main(void) { const int x = 3; void *p; p = &x; return 0; }" == none
#guard lunitOf "int main(void) { int x; const void *p; int *q; p = &x; q = p; return 0; }"
  == none
-- the conversion is undefined if the pointer is not correctly aligned for
-- the type it is converted to (§6.3.2.3p7)
#guard qrun1 (asn p (cast (tn ["void"] 1) (bin .add (cast (tn ["unsigned", "char"] 1) p) (c 1))))
  (c 0) matches some (.error .misaligned)
#guard qrun1 (asn p (cast (tn ["void"] 1) (addr (idx a (c 2))))) (deref p)
  matches some (.ok (8, 30))

-- the conditional operator with two pointers to the same type, or a
-- pointer and a null pointer constant (§6.5.15p3, p6): only the operand
-- chosen is evaluated (§6.5.15p4)
#guard qrun1 (deref (.cond (c 1) p (addr (idx a (c 2))))) (c 0) matches some (.ok (20, 0))
#guard qrun1 (deref (.cond (c 0) p (addr (idx a (c 2))))) (c 0) matches some (.ok (30, 0))
#guard qrun1 (bin .eq (.cond (c 0) p (c 0)) (c 0)) (c 0) matches some (.ok (1, 0))
#guard qrun1 (bin .eq (.cond (c 1) (c 0) p) (c 0)) (c 0) matches some (.ok (1, 0))
#guard qrun1 (deref (.cond (c 1) p (.postfix false p))) p matches some (.ok (20, 4))
#guard qrun1 (deref (.cond (c 0) p (.postfix false p))) p matches some (.ok (20, 8))
-- the types of the operands are those §6.5.15p3 allows
#guard qty dm σp (.cond (c 1) p (cast (tn ["long"] 1) p)) matches none
#guard qty dm σp (.cond (c 1) p (c 1)) matches none
-- a pointer to `void` beside a pointer to an object type that is a cast
-- of what is no integer constant expression: not of the fragment
#guard qty dm σp (.cond (c 1) (cast (tn ["void"] 1) p) p) matches none
-- a null pointer constant `(void *)0` takes the type of the other
-- operand (§6.3.2.3p3, §6.5.15p6); `(void *)1` is a pointer to `void`
#guard qty dm σp (.cond (c 1) (cast (tn ["void"] 1) (c 0)) p) matches
  some (.rv (.pointer _ (.int .int)))
#guard qty dm σp (.cond (c 1) p (.paren (cast (tn ["void"] 1) (bin .sub (c 1) (c 1))))) matches
  some (.rv (.pointer _ (.int .int)))
#guard qty dm σp (.cond (c 1) (cast (tn ["void"] 1) (c 1)) p) matches some (.rv (.pointer _ .void))
#guard lunitOf "int main(void) { int x = 3; return *(x ? &x : (void *)0) - 3; }" == some ["main"]
#guard lunitOf "int main(void) { int x = 3; return *(x ? (void *)(1 - 1) : &x) - 3; }"
  == some ["main"]
#guard coreRun "int main(void) { int x = 3; return *(x ? &x : ((void *)0)); }" == some 3
#guard lunitOf "int main(void) { int x = 3; int *p = x ? &x : (void *)0; return p == 0; }"
  == some ["main"]
-- `(void *)1` is no null pointer constant: the result is a pointer to
-- `void`, which is not dereferenced (§6.5.3.2p2)
#guard lunitOf "int main(void) { int x = 3; return *(x ? &x : (void *)1); }" == none
#guard qty dm σp (.cond (c 1) (cast (tn ["void"] 1) p) (cast (tn ["void"] 1) p))
  matches some (.rv (.pointer _ .void))
#guard lunitOf "int main(void) { int x = 1; int y = 2; int *p; p = x ? &x : &y; return *p - 1; }"
  == some ["main"]
#guard lunitOf "int main(void) { int x = 1; int *p; p = x ? 0 : &x; return p != 0; }"
  == some ["main"]
-- a pointer to `void` and a pointer to an object type: a pointer to
-- `void`; the result points to a type with the qualifiers of both
-- (§6.5.15p6)
#guard lunitOf "int main(void) { int x = 1; void *v; int *p; v = &x; p = x ? v : &x;
  return *p - 1; }" == some ["main"]
#guard lunitOf "int main(void) { int x = 1; const int y = 2; const int *p; p = x ? &x : &y;
  return *p - 1; }" == some ["main"]
#guard lunitOf "int main(void) { int x = 1; int *p; const int *q; q = &x;
  p = x ? &x : q; return 0; }" == none
#guard lunitOf "int main(void) { int x = 1; long y = 2; void *p; p = x ? &x : &y; return 0; }"
  == none

/-! ## Arrays of unknown size at file scope -/

/-- The identifiers and types of the objects `lunit` reads from a source text. -/
def lobjTys (src : String) : Option (List (String × CType)) :=
  (lunitIn (fun _ => default) src).map fun r => r.2.map fun o => (o.name, o.ty)

-- an object with static storage duration of an array of unknown size has
-- the elements up to the last its initializer initializes (§6.7.9p22, §6.9.2)
#guard lobjTys "int a[] = {1, 2, 3}; int main(void) { return a[2] - 3; }"
  == some [("a", .array (.int .int) 3)]
#guard lobjTys "char s[] = \"ab\"; int main(void) { return s[1] - 98 + s[2]; }"
  == some [(".lit.97.98", .array (.int .char) 3), ("s", .array (.int .char) 3)]
#guard lobjTys "int m[][2] = {{1, 2}, {3, 4}, {5}}; int main(void) { return m[2][0] - 5 + m[2][1]; }"
  == some [("m", .array (.array (.int .int) 2) 3)]
#guard lobjTys "int a[] = {[4] = 1}; int *p = a + 4; int main(void) { return *p - 1 + a[0]; }"
  == some [("a", .array (.int .int) 5), ("p", .pointer {} (.int .int))]
#guard lobjTys "const int t[] = {1, [5] = 2, 3}; int main(void) { return t[6] - 3; }"
  == some [("t", .array (.int .int) 7)]
#guard lobjTys "struct P { int x; long y; } ps[] = { { 1, 2 }, { 3, 4 } };
  int main(void) { return ps[1].x - 3; }" == some [("ps", .array (.composite .struct "P") 2)]
#guard coreRun "int a[] = {[4] = 1}; int *p = a + 4; int main(void) { return *p - 1 + a[0]; }"
  == some 0
#guard coreRun "int m[][2] = {{1, 2}, {3, 4}, {5}}; int main(void) { return m[2][0] - 5 + m[2][1]; }"
  == some 0
#guard coreRun "char s[] = \"ab\"; int main(void) { return s[1] - 98 + s[2]; }" == some 0
-- an array of pointers, initialized with addresses (§6.6p9)
#guard lobjTys "int x; int *a[] = {&x, &x}; int main(void) { *a[1] = 2; return x - 2; }"
  == some [("x", .int .int), ("a", .array (.pointer {} (.int .int)) 2)]
#guard coreRun "int x; int *a[] = {&x, &x}; int main(void) { *a[1] = 2; return x - 2; }"
  == some 0
-- without an initializer, a tentative definition, completed only at the
-- end of the unit (§6.9.2p2), to one element
#guard lobjsOf "int a[]; int main(void) { return 0; }" == some [("a", false)]

-- pointers to `void` as parameters and return types of functions
-- (§6.7.6.3, §6.9.1p3), converted implicitly by `return` (§6.8.6.4p3)
#guard lunitOf "void *id(void *p) { return p; }
  int main(void) { int x = 3; int *q; q = id(&x); return *q - 3; }" == some ["id", "main"]
#guard coreRun "void *id(void *p) { return p; }
  int main(void) { int x = 3; int *q; q = id(&x); return *q - 3; }" == some 0
#guard lunitOf "void *id(void *p); int main(void) { int x = 3; int *q; q = id(&x);
  return *q - 3; } void *id(void *p) { return p; }" == some ["main", "id"]
#guard lunitOf "int *f(void *p) { return p; } int main(void) { int x = 3; return *f(&x) - 3; }"
  == some ["f", "main"]
#guard lunitOf "void *f(int *p) { return p; } int main(void) { return f(0) != 0; }"
  == some ["f", "main"]
#guard lunitOf "int g(void *a[], int n) { return n; } int main(void) { return g(0, 0); }"
  == some ["g", "main"]
#guard lunitOf "void *f(const int *p) { return p; } int main(void) { return 0; }" == none
#guard lunitOf "const void *f(void) { return 0; } int main(void) { return 0; }" == some ["f", "main"]
-- converted implicitly by an initializer (§6.7.9p11), in a block and at
-- file scope, in a list too
#guard lunitOf "int main(void) { int x = 3; void *p = &x; int *q = p; return *q - 3; }"
  == some ["main"]
#guard lunitOf "int main(void) { int x = 3; void *a[2] = { &x, &x }; int *q = a[1];
  return *q - 3; }" == some ["main"]
#guard lunitOf "int x; void *p = &x; int main(void) { int *q = p; return *q; }" == some ["main"]
#guard lunitOf "int x; void *a[2] = { &x, 0 }; int *q = (void *)&x;
  int main(void) { int *r = a[0]; return *r + *q; }" == some ["main"]
#guard coreRun "int x; void *a[2] = { &x, 0 }; int *q = (void *)&x;
  int main(void) { int *r = a[0]; return *r + *q; }" == some 0
#guard lunitOf "int main(void) { const int x = 3; void *p = &x; return 0; }" == none
#guard lunitOf "int main(void) { int x; const void *p = &x; int *q = p; return 0; }" == none


-- an operand of pointer type of `!`, `&&` and `||`, and the first operand
-- of `?:`, compared with a null pointer (§6.5.3.3p5, §6.5.13p3, §6.5.14p3,
-- §6.5.15p4)
#guard qrun1 (.unary "!" p) (c 0) matches some (.ok (0, 0))
#guard qrun1 (.unary "!" (cast (tn ["int"] 1) (c 0))) (c 0) matches some (.ok (1, 0))
#guard qrun1 (bin .land p (c 2)) (c 0) matches some (.ok (1, 0))
#guard qrun1 (bin .lor (c 0) (cast (tn ["int"] 1) (c 0))) (c 0) matches some (.ok (0, 0))
#guard qrun1 (.cond p (c 3) (c 4)) (c 0) matches some (.ok (3, 0))
#guard qrun1 (.cond (cast (tn ["int"] 1) (c 0)) (c 3) (c 4)) (c 0) matches some (.ok (4, 0))
#guard lunitOf "int main(void) { int x = 3; int *p = &x; int *q = 0;
  return !p + (p && x) + (q || x) + (q ? 5 : 0) + (p ? 0 : 7) - 2; }" == some ["main"]
#guard coreRun "int main(void) { int x = 3; int *p = &x; int *q = 0;
  return !p + (p && x) + (q || x) + (q ? 5 : 0) + (p ? 0 : 7) - 2; }" == some 0
-- not a structure (§6.5.13p2)
#guard lunitOf "struct s { int a; }; int main(void) { struct s v; v.a = 0; return v && 1; }"
  == none

/-! ## Integer constant expressions and the elaborator (§6.6p6) -/

/-- The surface semantics with the enumeration constant `RED = 2`. -/
def σe : PEnv := { σp with ids := fun y => if y == "RED" then some (.enumC 2) else σp.ids y }

/-- The elaborator's state with `RED = 2` in scope. -/
def stE : Elab.St := { dm := dm, ids := [[("RED", .enumConst 2)]] }

/-- What the elaborator makes of an expression: whether its core
expression is an integer constant expression (`iceExpr`), and what it
folds it to. -/
def elabIce (e : Ast.Expr) : Option (Bool × Option Elab.CVal) :=
  match Elab.elabExpr 50 e stE with
  | .ok (v, s) => some (Elab.iceExpr v.e, Elab.constVal s.dm s.tenv (fun x => s.isGlobalName x) v.e)
  | .error _ => none

/-- `iceVal` and the elaborator agree on `e` (`elab_iceVal_const`,
`elabICE_iceVal`, `isNullConst_iceVal`): the elaborator's core expression is
an integer constant expression that it folds to the value `iceVal` gives,
`elabICE` gives that type and value, and `isNullConst` says what `nullConst`
says. -/
def iceAgrees (e : Ast.Expr) : Bool :=
  match iceVal dm σe e, elabIce e, (Elab.elabICE 50 e "e" stE).toOption,
    (Elab.elabExpr 50 e stE).toOption.bind fun (v, s) => (Elab.isNullConst v s).toOption with
  | some (k, x), some (true, some (.int k' x')), some ((k2, x2), _), some (b, _) =>
    k == k' && x == x' && k == k2 && x == x2 && b == nullConst dm σe e
  | _, _, _, _ => false

def ice : Ast.Expr := .ident "RED"

#guard [c 0, c 7 .ulong, .const (.char 97 .int), ice, bin .sub (c 3) (c 3), bin .sub ice (c 2),
  cast (tn ["unsigned", "char"]) (c 256), cast (tn ["_Bool"]) (c 3), cast (tn ["char"]) (c 300),
  .cond (c 1) (c 0) (c 2 .long), .cond (c 0) (c 1 .uint) ice, bin .land (c 0) (c 1),
  bin .lor (c 0) ice, .unary "+" (.const (.char 3 .char)), .unary "-" (c 3 .uint),
  .unary "!" (c 3 .uint), .unary "~" (c 3 .long), bin .shl (c 1 .long) (c 3 .uint),
  bin .lt (c 1 .long) (c 3 .uint), bin .eq (neg (c 1)) (c 4294967295 .uint),
  bin .mul (c 6) (c 7), bin .rem (neg (c 7)) (c 2), bin .bxor (c 5) (c 3 .ullong),
  .paren (bin .ne (c 1) (c 1))].all iceAgrees
-- the value, the type, and the null pointer constants (§6.3.2.3p3)
#guard iceVal dm σe (bin .sub ice (c 2)) == some (.int, 0) && nullConst dm σe (bin .sub ice (c 2))
#guard iceVal dm σe (.cond (c 0) (c 1 .uint) ice) == some (.uint, 2)
#guard iceVal dm σe (.unary "-" (c 3 .uint)) == some (.uint, 4294967293)
-- not integer constant expressions (§6.6p3, p4): no value, and the
-- elaborator's `elabICE` rejects them too
#guard iceVal dm σe (bin .div (c 1) (c 0)) == none && (Elab.elabICE 50 (bin .div (c 1) (c 0)) "e" stE).toOption.isNone
#guard iceVal dm σe (.comma (c 1) (c 0)) == none
#guard iceVal dm σe a == none

/-- The theorem applies: the elaborator's `elabICE` gives the type and the
value of an integer constant expression of the fragment. -/
example (n : Nat) (e : Ast.Expr) (s s' : Elab.St) (ctx : Ctx Stmt) (env : C.Env) {m0 : Mem}
    (hm : Small dm ctx m0) (ha : PAgrees dm σp s ctx env) (hc : ctx.dm = dm)
    {k k' : IntKind} {x x' : Int} (hi : iceVal dm σp e = some (k, x))
    (hst : ∀ y, s'.isGlobalName y = true → env.lookup y = none)
    (hgf : ∀ y q, ctx.funPtrs.lookup y = some q → ctx.globals.lookup y = none)
    (hfp : ∀ f, f.startsWith Elab.Fp.pre = true → ctx.funPtrs.lookup f = none)
    (he : Elab.elabICE (n + 1) e "e" s = .ok ((k', x'), s')) : k' = k ∧ x' = x :=
  elabICE_iceVal psane_lp64 hc hm ha hi hst hgf hfp he

/-- The theorem applies: the elaborator's null pointer constants are the
surface semantics'. -/
example (n : Nat) (e : Ast.Expr) (s s' s'' : Elab.St) (ctx : Ctx Stmt) (env : C.Env) {m0 : Mem}
    (hm : Small dm ctx m0) (ha : PAgrees dm σp s ctx env) (hc : ctx.dm = dm)
    {k : IntKind} {x : Int} {v : Elab.EV} {b : Bool} (hi : iceVal dm σp e = some (k, x))
    (he : Elab.elabExpr n e s = .ok (v, s')) (hn : Elab.isNullConst v s' = .ok (b, s'')) :
    b = true → nullConst dm σp e = true :=
  (isNullConst_iceVal psane_lp64 hc hm ha hi he hn).2.1


/-! ### Bit-fields (§6.7.2.1p9–p11) -/

-- the value of a bit-field from its bits: two's complement for `int`
-- (§6.2.6.2p2), unsigned for `unsigned int` and `_Bool`
#guard bfValue DataModel.lp64 .int 3 5 == -3 && bfValue DataModel.lp64 .int 3 3 == 3
#guard bfValue DataModel.lp64 .uint 3 5 == 5 && bfValue DataModel.lp64 .bool 1 1 == 1
#guard bfValue DataModel.lp64 .int 32 4294967295 == -1
-- promoted to `int` where it has all the values (§6.3.1.1p2)
#guard bfKind DataModel.lp64 .uint 31 == .int && bfKind DataModel.lp64 .uint 32 == .uint
#guard bfKind DataModel.lp64 .int 32 == .int && bfKind DataModel.lp64 .bool 1 == .int
-- whatever the rank of the declared type (§6.7.2.1p10, §6.3.1.1p1), up to the
-- width of `int`; a wider one has the declared type (§6.7.2.1p5)
#guard [IntKind.long, .llong].all fun k => [3, 31, 32].all (bfKind DataModel.lp64 k · == .int) &&
  [33, 40, 64].all (bfKind DataModel.lp64 k · == k)
#guard [IntKind.ulong, .ullong].all fun k => [3, 31].all (bfKind DataModel.lp64 k · == .int) &&
  bfKind DataModel.lp64 k 32 == .uint && [33, 40, 64].all (bfKind DataModel.lp64 k · == k)
#guard bfKind DataModel.ilp32 .long 32 == .int && bfKind DataModel.ilp32 .ulong 32 == .uint &&
  bfKind DataModel.ilp32 .ullong 33 == .ullong
-- and so does the elaborator
#guard (List.range 65).all fun w => IntKind.all.all fun k => [DataModel.lp64, .ilp32].all fun dm =>
  Elab.bitKind dm k w == bfKind dm k w
-- storing: the value modulo 2 ^ w (§6.3.1.3p2); -1 in 3 bits reads back as -1
#guard bfBits 3 (-1) == 7 && bfValue DataModel.lp64 .int 3 (bfBits 3 (-1)) == -1
#guard bfBits 3 9 == 1 && bfValue DataModel.lp64 .uint 3 (bfBits 3 9) == 1
-- the bytes: 5 bits from bit 6 are bits 6, 7 of byte 0 and bits 0 to 2 of
-- byte 1; the other bits keep their values (§3.14p2)
#guard bfMask 6 5 0 == 0xc0 && bfMask 6 5 1 == 0x07 && bfCount 6 5 == 2
#guard bfByte 6 5 0 (0x1f <<< 6) 0x3f == 0xff && bfByte 6 5 1 (0x1f <<< 6) 0xf8 == 0xff
#guard bfByte 6 5 0 0 0xff == 0x3f && bfByte 6 5 1 0 0xff == 0xf8
-- a byte that is all the bit-field's is written without its old value
#guard bfMask 0 16 1 == 255 && bfByte 0 16 1 0xab00 0x12 == 0xab

/-- The theorem applies: the elaborator's code that reads a bit-field
(`Elab.rval`) gives the surface value. -/
example (ctx : Ctx Stmt) (env : C.Env) (hc : ctx.dm = DataModel.lp64) {lv : Expr}
    {r : Mem → Except UB SV} (h : LEv DataModel.lp64 ctx env lv r) :
    REv DataModel.lp64 ctx env (Elab.bitValue DataModel.lp64 (Elab.bitWork DataModel.lp64 13 7)
        (Elab.bitLoad DataModel.lp64 (fun i => Elab.elemLv DataModel.lp64 (.int .uchar) lv i) 13 7)
        7 .int) (.int (Elab.bitKind DataModel.lp64 .int 7))
      (fun m => (r m).bind fun v => (bfRaw DataModel.lp64 m v.toPtr 13 (bfCount 13 7)).map
        fun x => .int (bfValue DataModel.lp64 .int 7 (x / 2 ^ (13 % 8) % 2 ^ 7))) :=
  REv.bitRead psane_lp64 hc h (by decide) (by decide) (by decide) (by decide)

/-- And for one that an `unsigned int` has no room for (`WorkK`). -/
example (ctx : Ctx Stmt) (env : C.Env) (hc : ctx.dm = DataModel.lp64) {lv : Expr}
    {r : Mem → Except UB SV} (h : LEv DataModel.lp64 ctx env lv r) :
    REv DataModel.lp64 ctx env (Elab.bitValue DataModel.lp64 (Elab.bitWork DataModel.lp64 3 50)
        (Elab.bitLoad DataModel.lp64 (fun i => Elab.elemLv DataModel.lp64 (.int .uchar) lv i) 3 50)
        50 .llong) (.int (Elab.bitKind DataModel.lp64 .llong 50))
      (fun m => (r m).bind fun v => (bfRaw DataModel.lp64 m v.toPtr 3 (bfCount 3 50)).map
        fun x => .int (bfValue DataModel.lp64 .llong 50 (x / 2 ^ (3 % 8) % 2 ^ 50))) :=
  REv.bitRead psane_lp64 hc h (by decide) (by decide) (by decide) (by decide)
/-! ## Array sizes, array designators and `case` labels: integer constant expressions (§6.6p6) -/

-- the value of an integer constant expression (`caseVal`), and the size of
-- an array (`lsize`), an integer constant as before
#guard lsize dm (fun _ => none) (bin .mul (c 2) (c 3)) == some 6 && lsize dm (fun _ => none) (c 4) == some 4
#guard caseVal dm (fun _ => none) (cast (tn ["char"]) (c 300)) == some 44
#guard caseVal dm (fun _ => none) (neg (c 1)) == some (-1)
#guard caseVal dm (fun _ => none) (bin .div (c 1) (c 0)) == none && caseVal dm (fun _ => none) (.comma (c 1) (c 2)) == none
-- the size of an array (§6.7.6.2p1), at file scope and in a block
#guard lobjsOf "int a[2*3]; int main(void) { int b[4-1] = {1, 2, 3}; return b[2] - 3 + a[5]; }"
  == some [("a", false)]
#guard coreRun "int a[2*3]; int main(void) { int b[(4-1)] = {1, 2, 3}; return b[2] + a[5]; }"
  == some 3
#guard lunitOf "int main(void) { int b[(char)258][1 << 1]; b[1][1] = 4; return b[1][1]; }"
  == some ["main"]
#guard coreRun "int main(void) { int b[(char)258][1 << 1]; b[1][1] = 4; return b[1][1]; }"
  == some 4
-- not greater than zero (§6.7.6.2p1), not a constant expression (§6.6p3,
-- p6: a variable length array is not of the fragment)
#guard lunitOf "int main(void) { int b[1-1]; return 0; }" == none
#guard lunitOf "int a[2-3]; int main(void) { return 0; }" == none
#guard lunitOf "int main(void) { int n = 2; int b[n]; return 0; }" == none
#guard lunitOf "int main(void) { int b[(1, 2)]; return 0; }" == none
-- array designators (§6.7.9p6), and the size an initializer gives an
-- array of unknown size (§6.7.9p22)
#guard lunitOf "int main(void) { int c[] = {[2*2-1] = 5}; return c[3] - 5; }" == some ["main"]
#guard coreRun "int main(void) { int c[] = {[2*2-1] = 5, [0 ? 1 : 2] = 6}; return c[3] + c[2]; }"
  == some 11
#guard lobjsOf "int c[] = {[1+2] = 5, [(char)257] = 4}; int main(void) { return c[3] - c[1]; }"
  == some [("c", true)]
#guard initOf "int c[] = {[1+2] = 5, [(char)257] = 4}; int main(void) { return c[3] - c[1]; }"
  == some [(12, 5), (4, 4)]
-- a negative designator is not of the fragment (§6.7.9p6)
#guard lunitOf "int main(void) { int c[4] = {[1-2] = 5}; return 0; }" == none
-- `case` labels (§6.8.4.2p3)
#guard lunitOf "int main(void) { int x = 6; switch (x) { case 2*3: return 1; case -1: return 2; }
  return 0; }" == some ["main"]
#guard coreRun "int main(void) { int x = 6; switch (x) { case 2*3: return 1; case -1: return 2; }
  return 0; }" == some 1
#guard coreRun "int main(void) { int x = -1; switch (x) { case 2*3: return 1; case -1: return 2; }
  return 0; }" == some 2
-- the size of the array declarator of a parameter (§6.7.6.2p1, §6.7.6.3p7)
#guard paramTys "int f(int a[2*2]) { return a[0]; } int main(void) { return 0; }" ==
  some [[.pointer {} (.int .int)], []]
#guard paramTys "int f(int a[2-2]) { return 0; } int main(void) { return 0; }" == none

/-- The theorem applies in any scope: `elabICE` gives the value of an
integer constant expression of the fragment, with the state unchanged. -/
example (n : Nat) (e : Ast.Expr) (s s' : Elab.St) (hd : s.dm = dm) {w : Int} {p : IntKind × Int}
    (hw : caseVal dm (fun _ => none) e = some w) (he : Elab.elabICE n e "e" s = .ok (p, s')) :
    p.2 = w ∧ s' = s :=
  elabICE_caseVal psane_lp64.sane hw hd he

/-! ## Pointers converted to pointers to more qualified types -/

-- a pointer to a type converted, as if by assignment, to a pointer to a
-- qualified version of it (§6.5.16.1p1, §6.5.2.2p7, §6.7.9p11)
#guard lunitOf "int f(const int *p) { return *p; } int main(void) { int x = 3; return f(&x) - 3; }"
  == some ["f", "main"]
#guard coreRun "int f(const int *p) { return *p; } int main(void) { int x = 3; return f(&x); }"
  == some 3
#guard lunitOf "int main(void) { int x = 3; const int *p; p = &x; return *p - 3; }"
  == some ["main"]
#guard lunitOf "int main(void) { int x = 3; int *q = &x; const int *p = q; return *p - 3; }"
  == some ["main"]
-- not the other way, nor between pointers to pointers (§6.5.16.1p1,
-- §6.7.6.1p2: `const int *` and `int *` are not compatible)
#guard lunitOf "int main(void) { const int x = 3; int *p; p = &x; return 0; }" == none
#guard lunitOf "int main(void) { int x = 3; int *p = &x; const int **q; q = &p; return 0; }"
  == none

/-! ## Parameters of function declarations declared as arrays -/

-- adjusted to pointers to the element type (§6.7.6.3p7), named or not,
-- of a size that is none or an integer constant greater than zero
#guard lunitOf "int f(int []); int main(void) { int a[2] = {1, 2}; return f(a) - 3; }
  int f(int a[]) { return a[0] + a[1]; }" == some ["main", "f"]
#guard coreRun "int f(int []); int main(void) { int a[2] = {1, 2}; return f(a); }
  int f(int a[]) { return a[0] + a[1]; }" == some 3
#guard lunitOf "int f(int a[2]); int main(void) { int a[2] = {1, 2}; return f(a) - 3; }
  int f(int *a) { return a[0] + a[1]; }" == some ["main", "f"]
#guard lunitOf "int g(char *[]); int main(void) { return 0; } int g(char **p) { return 0; }"
  == some ["main", "g"]
#guard lunitOf "int g(const int [3]); int main(void) { return 0; }
  int g(const int *p) { return 0; }" == some ["main", "g"]
-- the size is greater than zero (§6.7.6.2p1); a declaration of the
-- function of another type is not of the fragment (§6.7p4)
#guard lunitOf "int g(int [0]); int main(void) { return 0; } int g(int *p) { return 0; }" == none
#guard lunitOf "int g(int []); int main(void) { return 0; } int g(long *p) { return 0; }" == none

/-! ## Structure and union types declared in blocks (§6.2.1p4, §6.7.2.3) -/

-- `elab_lstmt` applies to the statements whose blocks declare no tag
#guard noTagDecl sw && noTagDecl gt
#guard !noTagDecl (.compound [.decl 1 (.decl [.suRef false "P"] [])])
example (n : Nat) (st : Ast.Stmt) (s s' : Elab.St) (ctx : Ctx Stmt) (env : C.Env) (cs : Stmt)
    (ha : PAgrees dm σp s ctx env) (hc : ctx.dm = dm) (hok : lstmtOk dm σp st = true)
    (hnt : noTagDecl st = true)
    (he : Elab.elabStmt n st s = .ok (cs, s')) (m : Mem) (r : LRes) (hm : Small dm ctx m)
    (hr : LRun dm σp m st none r) (hf : r.bad = false) :
    ∃ f, Interp.execStmt ctx env f cs none m = lcoreOut r :=
  (elab_lstmt psane_lp64 hc hok ha hnt he hm hr hf).2

-- a member declaration of the fragment declares one member (`lmember`);
-- members declared together are first given one declaration each
-- (`Ast.splitUnit`)
#guard lunitOf "struct P { int x, y; }; int main(void) { return 0; }" == some ["main"]

/-- The types of the core program the elaborator gives for a source
text, by their tags. -/
def coreTagsOf (src : String) : Option (List String) :=
  match Id.run (safecc.Front.parseFile Target.rv64 (fun _ => (none : Option String)) "main.c"
      (src ++ "\n")) with
  | .ok tu => match Elab.elabUnit Target.rv64.dataModel tu with
    | .ok (p, _) => some (p.composites.map (·.tag))
    | .error _ => none
  | .error _ => none

/-- A structure type defined in a function body, and an object of it. -/
def blkP : String := "int f(void) { struct P { int x; int y; } p = {1, 2}; return p.y; }
int main(void) { return f(); }"
#guard lunitOf blkP == some ["f", "main"]
#guard coreRun blkP == some 2
-- its core tag has a `.`, which no identifier has (§6.4.2.1p1)
#guard coreTagsOf blkP == some ["P.b0"]
-- §6.2.1p4: a tag declared in a block hides the tag of the enclosing
-- scope until the end of the block
def shadowP : String := "struct P { int a; };
int main(void) { struct P q = {5}; int r = 0;
  { struct P { int x; int y; } p = {1, 2}; r = p.y; }
  { struct P z = {3}; r = r + z.a; }
  return r + q.a; }"
#guard lunitOf shadowP == some ["main"]
#guard coreRun shadowP == some 10
#guard coreTagsOf shadowP == some ["P", "P.b0"]
-- the tag is not in scope after the block (§6.2.1p4)
#guard lunitOf "int main(void) { { struct P { int x; } p = {1}; } struct P q; return 0; }" == none
-- the tag of a block is not in scope at file scope after the function
#guard lunitOf "int f(void) { struct P { int x; } p = {1}; return p.x; }
struct P g; int main(void) { return 0; }" == none
-- the same tag in two functions names two types
def twoF : String := "int f(void) { struct P { int x; } p = {1}; return p.x; }
int g(void) { struct P { int x; int y; } p = {2, 3}; return p.y; }
int main(void) { return f() + g(); }"
#guard lunitOf twoF == some ["f", "g", "main"]
#guard coreRun twoF == some 4
#guard coreTagsOf twoF == some ["P.b0", "P.b1"]
-- a file-scope definition after a function that defines a type in a block
#guard coreRun "int f(void) { struct P { int x; } p = {4}; return p.x; }
struct P { int a; int b; }; int main(void) { struct P q = {1, 2}; return f() + q.b; }" == some 6
-- a definition in a loop body: one type, not one for each iteration
-- (§6.8.5p5, §6.2.4p6)
def loopP : String := "int main(void) { int i = 0; int r = 0;
  while (i < 3) { struct P { int x; } p = {i}; r = r + p.x; i = i + 1; }
  return r; }"
#guard lunitOf loopP == some ["main"]
#guard coreRun loopP == some 3
#guard coreTagsOf loopP == some ["P.b0"]
-- the controlling expression of `do` is after its body
#guard coreRun "int main(void) { int r = 0; do { struct P { int x; } p = {4}; r = p.x; } while (0);
  return r; }" == some 4
-- §6.7.2.3p7: `struct P;` declares a new incomplete type in the block,
-- hiding the outer `struct P`; its definition in the block completes it
def fwdP : String := "struct P { int a; };
int main(void) { struct P q = {5}; { struct P; struct P { int x; int y; } p = {1, 2}; q.a = q.a + p.y; }
  return q.a; }"
#guard lunitOf fwdP == some ["main"]
#guard coreRun fwdP == some 7
-- a tag defined twice in the same block (§6.7.2.3p1)
#guard lunitOf "int main(void) { struct P { int x; } p = {1}; struct P { int y; } q = {2};
  return 0; }" == none
#guard coreRun "int main(void) { struct P { int x; } p = {1}; struct P { int y; } q = {2};
  return 0; }" == none
-- a `for` declaration of an object of a structure type defined in the body
#guard coreRun "int main(void) { int r = 0; for (int i = 0; i < 2; i = i + 1) { union U { int x; } u = {i};
  r = r + u.x + 1; } return r; }" == some 3

-- §6.7.2.3p6: a structure or union specifier without a tag declares a
-- new type, in a block too; the elaborator names each by the number of
-- such types before it
def anonB : String := "int main(void) { struct { int x; int y; } v = {1, 2};
  union { int a; char c; } u = {5}; struct { int x; } w; w.x = 4;
  return v.y + u.a + w.x; }"
#guard lunitOf anonB == some ["main"]
#guard coreRun anonB == some 11
#guard coreTagsOf anonB == some [".anon.b0", ".anon.b1", ".anon.b2"]
-- it hides no tag in scope, and counts with the types declared by a tag
def anonTagged : String := "struct P { int a; };
int main(void) { struct { int x; } v = {1}; struct P p = {2}; struct Q { int q; } q = {3};
  struct { long l; } w = {4}; return v.x + p.a + q.q + (int)w.l; }"
#guard lunitOf anonTagged == some ["main"]
#guard coreRun anonTagged == some 10
#guard coreTagsOf anonTagged == some ["P", ".anon.b0", "Q.b1", ".anon.b2"]
-- in a loop body: one type (§6.8.5p5)
#guard coreRun "int main(void) { int r = 0; for (int i = 0; i < 3; i = i + 1) {
  struct { int x; } p = {i}; r = r + p.x; } return r; }" == some 3
-- §6.7p2: without a declarator it declares nothing
#guard lunitOf "int main(void) { struct { int x; }; return 0; }" == none
-- with several declarators, the declarators after the first name it by
-- `Elab.anonTag` (`Ast.splitUnit`): all of one type (§6.7.2.3p5)
#guard lunitOf "int main(void) { struct { int x; } a, b; a.x = 2; b = a; return b.x; }"
  == some ["main"]
#guard coreRun "int main(void) { struct { int x; } a, b; a.x = 2; b = a; return b.x; }"
  == some 2
#guard lunitOf "int main(void) { struct { int x; } a, *p = &a, c[2]; p->x = 3; c[1] = a;
  return c[1].x; }" == some ["main"]
#guard coreRun "int main(void) { struct { int x; } a, *p = &a, c[2]; p->x = 3; c[1] = a;
  return c[1].x; }" == some 3

-- at file scope too, each specifier without a tag declares a new type,
-- numbered with those of the blocks
def anonF : String := "struct { int x; int y; } g = {1, 2};
union { int a; char c; } h;
int main(void) { struct { int z; } v = {3}; h.a = 4; return g.y + h.a + v.z; }
struct { long l; } k = {5};"
#guard lunitOf anonF == some ["main"]
#guard lobjsOf anonF == some [("g", true), ("h", false), ("k", true)]
#guard coreRun anonF == some 9
#guard coreTagsOf anonF == some [".anon.b0", ".anon.b1", ".anon.b2", ".anon.b3"]
-- with bit-fields, as a structure with a tag at file scope
#guard lunitOf "struct { unsigned a : 3; int b : 5; } g; int main(void) { return g.a + g.b; }"
  == some ["main"]
#guard coreRun "struct { unsigned a : 3; int b : 5; } g;
  int main(void) { g.a = 6; g.b = -9; return g.b + g.a; }" == some (-3)
-- §6.7p2: without a declarator it declares nothing
#guard lunitOf "struct { int x; }; int main(void) { return 0; }" == none
-- a member whose type is defined in the member list without a tag
#guard lunitOf "struct P { struct { int a; } in; } p; int main(void) { return 0; }" == some ["main"]

/-! ## Types defined in member lists (§6.2.1p4, §6.7.2.1, §6.7.2.3) -/

-- a structure or union type with a tag defined in a member list at file
-- scope: its tag is in scope at file scope after it, before the members
-- after it
def nestF : String := "struct S { struct T { int x; long y; } t; union U { int a; char c; } u;
  struct T t2; int z; };
struct S g;
int main(void) { struct S s; struct T t = {1, 2}; union U v; v.a = 3;
  s.t = t; s.t2.x = 4; s.u = v; s.z = 5; g.t.y = 6;
  return s.t.x + (int)s.t.y + s.u.a + s.t2.x + s.z + (int)g.t.y; }"
#guard lunitOf nestF == some ["main"]
#guard coreRun nestF == some 21
#guard coreTagsOf nestF == some ["T", "U", "S"]
-- in the member list of a type without a tag, and nested twice
def nestA : String := "struct { struct A { struct B { int b; } b; int a; } x; int y; } g;
int main(void) { struct B b = {2}; g.x.b = b; g.x.a = 3; g.y = 4; struct A a = g.x;
  return a.b.b + a.a + g.y; }"
#guard lunitOf nestA == some ["main"]
#guard coreRun nestA == some 9
#guard coreTagsOf nestA == some ["B", "A", ".anon.b0"]
-- types without a tag defined in member lists (§6.7.2.3p6): each a new
-- type, of a numbered core tag, also in the member list of a type without
-- a tag and around a type with a tag
def nestU : String := "struct S { struct { int a; long b; } in; union { int i; char c; } un;
  struct { struct T { int t; } t; struct { int d; } e; } m; int z; };
struct { struct { int a; } p; int q; } g = {{1}, 2};
int main(void) { struct S s; s.in.a = 1; s.in.b = 2; s.un.i = 3; s.m.t.t = 4; s.m.e.d = 5;
  s.z = 6; struct T t = s.m.t; g.p.a = g.p.a + 7;
  return s.in.a + (int)s.in.b + s.un.i + t.t + s.m.e.d + s.z + g.p.a + g.q; }"
#guard lunitOf nestU == some ["main"]
#guard coreRun nestU == some 31
#guard coreTagsOf nestU ==
  some [".anon.b0", ".anon.b1", "T", ".anon.b3", ".anon.b2", "S", ".anon.b5", ".anon.b4"]
-- a member of a type without a tag whose definition is not complete
-- yet, or of the type whose member list it is in, is not of the fragment
-- (§6.7.2.1p3, p8)
#guard lunitOf "struct S { struct { struct S s; } in; } y; int main(void) { return 0; }" == none
#guard lunitOf "struct S { struct { struct { struct S s; } in; } q; } y; int main(void) { return 0; }" == none
-- a member that points to a type of a tag that is not declared before
-- declares it (§6.7.2.3p8, `Ast.fwdUnit`)
#guard lunitOf "struct { struct { int a; } in; struct { struct S *p; } q; } y;
  int main(void) { return 0; }" == some ["main"]
-- const members of a type without a tag (§6.7.3p1)
#guard coreRun "struct S { struct { const int c; int d; } in; } g = {{4, 5}};
  int main(void) { g.in.d = 6; return g.in.c + g.in.d; }" == some 10
#guard lunitOf "struct S { struct { const int c; } in; } g;
  int main(void) { g.in.c = 1; return 0; }" == none
-- with bit-fields and const members in the inner type
#guard coreRun "struct S { struct T { unsigned a : 3; const int c; int d; } t; int z; } g = {{5, 7, 1}, 2};
  int main(void) { g.t.a = 6; return g.t.a + g.t.c + g.t.d + g.z; }" == some 16
#guard lunitOf "struct S { struct T { const int c; } t; } g;
  int main(void) { g.t.c = 1; return 0; }" == none
-- §6.7.2.3p1: a tag that names a type in scope, or the type whose member
-- list it is in, is not defined again
#guard lunitOf "struct S { struct S { int x; } t; }; int main(void) { return 0; }" == none
#guard lunitOf "struct T { int x; }; struct S { struct T { int x; } t; };
  int main(void) { return 0; }" == none
#guard lunitOf "struct S { struct T { int x; } t; struct T { int y; } u; };
  int main(void) { return 0; }" == none
-- §6.7.2.1p2: a member declaration that declares no member
#guard lunitOf "struct S { struct T { int x; }; int y; }; int main(void) { return 0; }" == none
-- regression: the declarators after the first of a type without a tag
-- (`Ast.splitUnit`, `anonTag`) are of that type, not of a type without a
-- tag defined in its member list (§6.7p1, §6.7.2.3p6)
#guard coreRun "struct { struct { int a; } in; int b; } x, y;
  int main(void) { y.b = 3; y.in.a = 4; return y.b + y.in.a; }" == some 7
#guard coreRun "struct { struct { char b; } in; long b; } x, y;
  int main(void) { return (int)sizeof(y); }" == some 16
#guard coreRun "int main(void) { struct { struct { char b; } in; long b; } x, y;
  return (int)sizeof(y); }" == some 16
#guard coreRun "struct S { struct { char b; } p, q; long b; } x;
  int main(void) { x.q.b = 2; return x.q.b + (int)sizeof(x.q); }" == some 3

/-! ## Structures with bit-fields (§6.7.2.1p9–p12) -/

/-- The members and alignment of the core type the elaborator gives the
first structure type of a source text. -/
def coreLayout (src : String) : Option (List (String × CType) × Nat) :=
  match Id.run (safecc.Front.parseFile Target.rv64 (fun _ => (none : Option String)) "main.c"
      (src ++ "\n")) with
  | .ok tu => match Elab.elabUnit Target.rv64.dataModel tu with
    | .ok (p, _) => p.composites.head?.map fun cd => (cd.members.map fun m => (m.name, m.ty), cd.align)
    | .error _ => none
  | .error _ => none

/-- The surface layout (`lpack`) of the members `ms` of a structure: the
members and alignment of its core type, and the bit-fields. -/
def surfLayout (ms : List LMem) :
    Option (List (String × CType) × Nat × List (String × String × Nat × Nat)) :=
  (lpack Target.rv64.dataModel [] false {} ms).map fun p =>
    (p.final.map fun m => (m.name, m.ty), p.align, p.bfs.map fun b => (b.name, b.run, b.bit, b.width))

-- the psABI's layout: bit-fields share a storage unit while they fit
-- in one of their declared type, and the structure is aligned as it
#guard surfLayout [.bits (some "a") .uint 3 {} false, .bits (some "b") .uint 5 {} false, .plain "c" (.int .int) {} 0]
  == some ([(".bf0", .array (.int .uchar) 1), ("c", .int .int)], 4,
    [("a", ".bf0", 0, 3), ("b", ".bf0", 3, 5)])
#guard coreLayout "struct S { unsigned a : 3; unsigned b : 5; int c; }; struct S g;
  int main(void) { return 0; }" == some ([(".bf0", .array (.int .uchar) 1), ("c", .int .int)], 4)
-- a bit-field that would cross a unit starts the next; `: 0` ends the unit
#guard surfLayout [.plain "x" (.int .char) {} 0, .bits (some "a") .uint 30 {} false, .bits none .int 0 {} false,
    .bits (some "f") .bool 1 {} false, .bits none .uint 3 {} false, .bits (some "b") .int 31 {} false]
  == some ([("x", .int .char), (".bf0", .array (.int .uchar) 15)], 4,
    [("a", ".bf0", 24, 30), ("f", ".bf0", 56, 1), ("b", ".bf0", 88, 31)])
#guard coreLayout "struct S { char x; unsigned a : 30; int : 0; _Bool f : 1; unsigned : 3;
  int b : 31; }; struct S g; int main(void) { return 0; }"
  == some ([("x", .int .char), (".bf0", .array (.int .uchar) 15)], 4)
-- a named bit-field of a union is at its first bit, in a member of the
-- core type of its own (§6.7.2.1p16); the union is aligned as its type
#guard (lpack Target.rv64.dataModel [] true {} [.bits (some "a") .uint 3 {} false, .plain "c" (.int .char) {} 0,
    .bits none .int 0 {} false, .bits (some "b") .int 12 {} false]).map (fun p =>
      (p.final.map fun m => (m.name, m.ty), p.align, p.bfs.map fun b => (b.name, b.run, b.bit, b.width)))
  == some ([(".bf0", .array (.int .uchar) 1), ("c", .int .char), (".bf1", .array (.int .uchar) 2)], 4,
    [("a", ".bf0", 0, 3), ("b", ".bf1", 0, 12)])
#guard coreLayout "union U { unsigned a : 3; char c; int : 0; int b : 12; }; union U g;
  int main(void) { return 0; }"
  == some ([(".bf0", .array (.int .uchar) 1), ("c", .int .char), (".bf1", .array (.int .uchar) 2)], 4)
-- an unnamed bit-field of a union with a width is not of the fragment
#guard (lpack Target.rv64.dataModel [] true {} [.bits none .uint 3 {} false]).isNone
-- where a volatile access takes whole units, the run has the padding of the last one, but no
-- byte of another member, and ends at `: 0`; sizes and offsets stay
#guard surfLayout [.bits (some "a") .uint 3 {} true, .plain "c" (.int .int) {} 0]
  == some ([(".bf0", .array (.int .uchar) 4), ("c", .int .int)], 4, [("a", ".bf0", 0, 3)])
#guard surfLayout [.bits (some "a") .uint 3 {} true, .plain "c" (.int .char) {} 0]
  == some ([(".bf0", .array (.int .uchar) 1), ("c", .int .char)], 4, [("a", ".bf0", 0, 3)])
#guard surfLayout [.bits (some "a") .uint 3 {} true, .bits none .char 0 {} true, .bits (some "b") .uint 8 {} true]
  == some ([(".bf0", .array (.int .uchar) 1), (".bf1", .array (.int .uchar) 3)], 4,
    [("a", ".bf0", 0, 3), ("b", ".bf1", 0, 8)])
#guard surfLayout [.bits (some "a") .uint 8 {} true, .flex "d" (.int .char) {} 0]
  == some ([(".bf0", .array (.int .uchar) 1)], 4, [("a", ".bf0", 0, 8)])
#guard (coreLayout "struct S { volatile unsigned a : 3; int : 0; unsigned b : 9; short c; }; struct S g;
  int main(void) { return 0; }") == some ([(".bf0", .array (.int .uchar) 4), (".bf1", .array (.int .uchar) 2), ("c", .int .short)], 4)
-- structure types with bit-fields are of the fragment, and objects of
-- them with static storage duration, whose ordinary members a program
-- may use
#guard lunitOf "struct S { unsigned a : 3; }; int main(void) { return 0; }" == some ["main"]
#guard lunitOf "struct S { unsigned a : 3; }; struct S s; int main(void) { return 0; }"
  == some ["main"]
#guard lunitOf "struct S { unsigned a : 3; unsigned b : 5; int c; }; struct S g;
  int main(void) { g.c = 4; return g.c; }" == some ["main"]
#guard coreRun "struct S { unsigned a : 3; unsigned b : 5; int c; }; struct S g;
  int main(void) { g.c = 4; return g.c; }" == some 4
#guard lunitOf "struct S { char x; unsigned a : 3; int c; }; struct S g;
  int main(void) { struct S *p = &g; p->c = 4; return p->c + p->x; }" == some ["main"]
#guard lunitOf "struct S { unsigned a : 3; int c; }; struct S g;
  int main(void) { struct S h = g; return h.c; }" == some ["main"]
-- a bit-field read (§6.3.2.1p2)
#guard lunitOf "struct S { char x; unsigned a : 3; int c; }; struct S g;
  int main(void) { return g.a; }" == some ["main"]
#guard lunitOf "struct S { char x; unsigned a : 3; int b : 5; }; struct S g;
  int main(void) { struct S *p = &g; return p->b + g.a; }" == some ["main"]
#guard coreRun "struct S { char x; unsigned a : 3; int b : 5; }; struct S g;
  int main(void) { struct S *p = &g; g.a = 6; g.b = -9; return p->b + g.a; }" == some (-3)
-- a store at statement level: the implementation's own object is in
-- scope in the whole unit
#guard lunitOf "struct S { char x; unsigned a : 3; int c; }; struct S g;
  int main(void) { g.a = 1; return g.a; }" == some ["main"]
#guard lunitOf "struct S { int a : 3; } g; int main(void) { g.a = 1; return g.a; }"
  == some ["main"]
#guard coreRun "struct S { int a : 3; } g; int main(void) { g.a = 1; return g.a; }" == some 1
#guard lunitOf "struct S { unsigned a : 3; int b : 5; } g;
  int f(int v) { g.b = v; return g.b; }
  int main(void) { int x = (g.a = 13); g.b = -2; int y = f(9); return x * 100 + y * 10 + g.a; }"
  == some ["f", "main"]
#guard coreRun "struct S { unsigned a : 3; int b : 5; } g;
  int f(int v) { g.b = v; return g.b; }
  int main(void) { int x = (g.a = 13); g.b = -2; int y = f(9); return x * 100 + y * 10 + g.a; }"
  == some 595
-- compound assignment and prefix `++`/`--` on bit-fields (§6.5.16.2p3,
-- §6.5.3.1p2): `E op= y` stores `E op (y)` converted to the bit-field
#guard lunitOf "struct S { int a : 3; unsigned b : 5; } g;
  int main(void) { g.a = 1; g.a += 2; g.b -= 1; ++g.a; --g.b; g.b <<= 1; return g.a + g.b; }"
  == some ["main"]
#guard coreRun "struct S { int a : 3; unsigned b : 5; } g;
  int main(void) { g.a = 1; g.a += 2; g.b -= 1; ++g.a; --g.b; g.b <<= 1; return g.a + g.b; }"
  == some 24
#guard lunitOf "struct S { unsigned a : 4; int c; } g;
  int f(int v) { g.c = v; g.a *= v + 1; int x = (g.a |= 1); return x + (g.a ^= 3); }
  int main(void) { g.a = 3; return f(2) * 10 + g.a; }" == some ["f", "main"]
#guard coreRun "struct S { unsigned a : 4; int c; } g;
  int f(int v) { g.c = v; g.a *= v + 1; int x = (g.a |= 1); return x + (g.a ^= 3); }
  int main(void) { g.a = 3; return f(2) * 10 + g.a; }" == some 200
-- postfix `++`/`--` on a bit-field (§6.5.2.4p2): the value before, which
-- the elaborator keeps in its own object
#guard lunitOf "struct S { int a : 3; } g; int main(void) { g.a++; return g.a; }" == some ["main"]
#guard lunitOf "struct S { int a : 3; } g; int main(void) { return g.a--; }" == some ["main"]
#guard lunitOf "struct S { unsigned a : 3; int b : 5; _Bool c : 1; } g;
  int main(void) { g.a = 7; int x = g.a++; int y = g.b--; g.c++; int z = g.c++;
    return x * 100 + y * 10 + g.a + g.b + z + g.c; }" == some ["main"]
#guard coreRun "struct S { unsigned a : 3; int b : 5; _Bool c : 1; } g;
  int main(void) { g.a = 7; int x = g.a++; int y = g.b--; g.c++; int z = g.c++;
    return x * 100 + y * 10 + g.a + g.b + z + g.c; }" == some 701
-- through a pointer: `p->f = v`, `p->f op= v`, `++p->f`, `p->f--`
#guard lunitOf "struct S { unsigned a : 3; int b : 5; } g;
  int main(void) { struct S *p = &g; p->a = 13; p->b += 3; ++p->a; int x = p->b--;
    int y = p->a++; return x * 100 + y * 10 + p->a + p->b; }" == some ["main"]
#guard coreRun "struct S { unsigned a : 3; int b : 5; } g;
  int main(void) { struct S *p = &g; p->a = 13; p->b += 3; ++p->a; int x = p->b--;
    int y = p->a++; return x * 100 + y * 10 + p->a + p->b; }" == some 369
#guard lunitOf "struct S { unsigned a : 4; int c; } g; struct T { struct S *q; } t;
  int f(struct S *p, int v) { p->a *= v; return p->a; }
  int main(void) { t.q = &g; g.a = 3; t.q->a |= 8; int r = f(&g, 2); return r * 10 + t.q->a; }"
  == some ["f", "main"]
#guard coreRun "struct S { unsigned a : 4; int c; } g; struct T { struct S *q; } t;
  int f(struct S *p, int v) { p->a *= v; return p->a; }
  int main(void) { t.q = &g; g.a = 3; t.q->a |= 8; int r = f(&g, 2); return r * 10 + t.q->a; }"
  == some 66
-- an automatic object without an initializer (its bit-fields are zero,
-- `lundefB`)
#guard lunitOf "struct S { unsigned a : 3; }; int main(void) { struct S s; return 0; }" == some ["main"]
-- structure and union types with bit-fields defined in a block
-- (§6.2.1p4), laid out as at file scope
#guard lunitOf "int main(void) { struct S { unsigned a : 3; int c; }; return 0; }" == some ["main"]
#guard lunitOf "int main(void) { struct S { int c; }; return 0; }" == some ["main"]
#guard lunitOf "int main(void) { struct S { unsigned a : 3; int c; }; return sizeof(struct S); }"
  == some ["main"]
#guard coreRun "int main(void) { struct S { unsigned a : 3; int c; }; return sizeof(struct S); }"
  == some 8
#guard lunitOf "int main(void) { union U { unsigned a : 3; char c; }; { struct S { char x;
    unsigned a : 30; int : 0; int b : 4; }; return sizeof(struct S) * 10 + sizeof(union U); } }"
  == some ["main"]
#guard coreRun "int main(void) { union U { unsigned a : 3; char c; }; { struct S { char x;
    unsigned a : 30; int : 0; int b : 4; }; return sizeof(struct S) * 10 + sizeof(union U); } }"
  == some 124
-- and its bit-fields read and stored through a pointer
#guard lunitOf "int g[2]; int main(void) { struct S { unsigned a : 3; int b : 5; };
  struct S *p = (struct S *)g; p->a = 13; p->b = -2; p->b += 1; return p->a * 10 + p->b; }"
  == some ["main"]
#guard coreRun "int g[2]; int main(void) { struct S { unsigned a : 3; int b : 5; };
  struct S *p = (struct S *)g; p->a = 13; p->b = -2; p->b += 1; return p->a * 10 + p->b; }"
  == some 49
-- and an object of such a type in a block with an initializer list
#guard lunitOf "int main(void) { struct S { unsigned a : 3; int c; } s = {1, 2}; return s.c; }"
  == some ["main"]
#guard coreRun "int main(void) { struct S { unsigned a : 3; int c; } s = {1, 2}; return s.a + s.c; }"
  == some 3
-- not C, or not of the fragment: a width greater than that of the type
-- (§6.7.2.1p4), a named bit-field of width 0 (§6.7.2.1p4), two members of a
-- name (§6.7.2.1p2 via §6.2.3p1), an unnamed bit-field of a union
#guard lunitOf "struct S { unsigned a : 33; }; int main(void) { return 0; }" == none
#guard lunitOf "struct S { unsigned a : 0; }; int main(void) { return 0; }" == none
#guard lunitOf "struct S { unsigned a : 3; int a; }; int main(void) { return 0; }" == none
#guard lunitOf "union U { unsigned : 3; int b; }; int main(void) { return 0; }" == none
#guard lunitOf "union U { unsigned a : 3; int a; }; int main(void) { return 0; }" == none
-- bit-fields of unions (§6.7.2.1p16): each starts at the first bit of the
-- union, so that a store to one changes the bits of the others it shares
#guard lunitOf "union U { unsigned a : 3; int b; }; int main(void) { return 0; }" == some ["main"]
#guard lunitOf "union U { unsigned a : 3; int b : 5; char c; } g;
  int main(void) { g.c = 0; g.b = -3; int x = g.b; g.a = 6; int y = g.a; g.a += 3; ++g.b;
    return x * 100 + y * 10 + g.a + g.b; }" == some ["main"]
#guard coreRun "union U { unsigned a : 3; int b : 5; char c; } g;
  int main(void) { g.c = 0; g.b = -3; int x = g.b; g.a = 6; int y = g.a; g.a += 3; ++g.b;
    return x * 100 + y * 10 + g.a + g.b; }" == some (-300 + 60 + 2 - 6)
#guard lunitOf "union U { unsigned a : 3; int b : 5; } g;
  int f(union U *p, int v) { p->b = v; return p->a; }
  int main(void) { return f(&g, 13) * 10 + g.b; }" == some ["f", "main"]
#guard coreRun "union U { unsigned a : 3; int b : 5; } g;
  int f(union U *p, int v) { p->b = v; return p->a; }
  int main(void) { return f(&g, 13) * 10 + g.b; }" == some (5 * 10 + 13)
-- in a structure
#guard lunitOf "union U { unsigned a : 3; int c; }; struct S { int x; union U u; } s;
  int main(void) { s.u.a = 9; return s.u.a + s.x; }" == some ["main"]
#guard coreRun "union U { unsigned a : 3; int c; }; struct S { int x; union U u; } s;
  int main(void) { s.u.a = 9; return s.u.a + s.x; }" == some 1
-- initializer lists of automatic objects with bit-fields (§6.7.9p9, p17,
-- p19): a named bit-field is a member that takes an initializer, stored
-- as by assignment (§6.5.16.1p2) in its bits (§6.7.2.1p10, §6.3.1.3);
-- the members without one are zero, bit-fields too (§6.7.9p10, p21)
#guard lunitOf "struct S { int a : 3; unsigned b : 5; int c; };
  int main(void) { struct S s = { 1, 2, 3 }; return s.a + s.b * 10 + s.c * 100; }" == some ["main"]
#guard coreRun "struct S { int a : 3; unsigned b : 5; int c; };
  int main(void) { struct S s = { 1, 2, 3 }; return s.a + s.b * 10 + s.c * 100; }" == some 321
#guard lunitOf "struct S { int a : 3; unsigned b : 5; int c; };
  int main(void) { struct S s = { .b = 4 }; return s.a + s.b * 10 + s.c * 100; }" == some ["main"]
#guard coreRun "struct S { int a : 3; unsigned b : 5; int c; };
  int main(void) { struct S s = { .b = 4 }; return s.a + s.b * 10 + s.c * 100; }" == some 40
#guard coreRun "struct S { int a : 3; unsigned b : 5; int c; };
  int main(void) { struct S s = { .c = 7, .a = -1 }; return s.a + s.b * 10 + s.c * 100; }"
  == some 699
-- the value converted to the width of the bit-field (§6.3.1.3)
#guard coreRun "struct S { int a : 3; unsigned b : 5; int c; };
  int main(void) { struct S s = { 9, 40, 3 }; return s.a + s.b * 10 + s.c * 100; }" == some 381
-- an unnamed bit-field takes no initializer (§6.7.9p9)
#guard lunitOf "struct S { unsigned a : 3; unsigned : 2; unsigned b : 4; int c; };
  int main(void) { struct S s = { 5, 6, 7 }; return s.a + s.b * 10 + s.c * 100; }" == some ["main"]
#guard coreRun "struct S { unsigned a : 3; unsigned : 2; unsigned b : 4; int c; };
  int main(void) { struct S s = { 5, 6, 7 }; return s.a + s.b * 10 + s.c * 100; }" == some 765
-- in a member, with and without its braces (§6.7.9p20), and with values
-- the program computes
#guard lunitOf "struct S { int a : 3; unsigned b : 5; }; struct T { int x; struct S s; };
  int f(int v) { struct T t = { v, { v + 1, v + 2 } }; return t.x + t.s.a * 10 + t.s.b * 100; }
  int main(void) { struct T u = { 1, 2, 3 }; return f(1) + u.s.b; }" == some ["f", "main"]
#guard coreRun "struct S { int a : 3; unsigned b : 5; }; struct T { int x; struct S s; };
  int f(int v) { struct T t = { v, { v + 1, v + 2 } }; return t.x + t.s.a * 10 + t.s.b * 100; }
  int main(void) { struct T u = { 1, 2, 3 }; return f(1) + u.s.b; }" == some 324
-- unions: the first named member, or the one designated (§6.7.9p17)
#guard lunitOf "union U { unsigned a : 3; int b : 5; };
  int main(void) { union U u = { 13 }; union U v = { .b = -3 }; return u.a * 10 + v.b; }"
  == some ["main"]
#guard coreRun "union U { unsigned a : 3; int b : 5; };
  int main(void) { union U u = { 13 }; union U v = { .b = -3 }; return u.a * 10 + v.b; }"
  == some 47
-- a type defined in the block
#guard lunitOf "int main(void) { struct S { unsigned a : 3; int b : 4; } s = { .b = -2, .a = 5 };
  return s.a * 10 + s.b; }" == some ["main"]
#guard coreRun "int main(void) { struct S { unsigned a : 3; int b : 4; } s = { .b = -2, .a = 5 };
  return s.a * 10 + s.b; }" == some 48
-- a bit-field in an element of an array
#guard coreRun "struct S { int a : 3; int c; };
  int main(void) { struct S s[2] = { { 1, 2 }, { -3 } }; return s[0].c * 10 + s[0].a - s[1].a + s[1].c; }" == some 24
#guard lunitOf "struct S { int a : 3; int c; };
  int main(void) { struct S s[2] = { { 1, 2 } }; return s[0].c; }" == some ["main"]
-- objects with static storage duration, elements of arrays too (§6.7.9p4): the
-- neighbours of a bit-field keep their bits, and a later initializer wins (p19)
#guard lunitOf "struct S { int a : 3; int c; } g = { 1, 2 }; int main(void) { return g.c; }" == some ["main"]
#guard coreRun "struct S { unsigned a : 3; int b : 6; int c; } g[2] = { { 1, 2, 3 }, { 15, -5, 4 } };
  int main(void) { return g[1].a * 100 + g[1].b * 10 + g[1].c + g[0].b; }" == some 656
#guard lunitOf "struct S { int a : 3; int c; };
  int main(void) { static struct S s = { 1, 2 }; return s.c; }" == some ["main"]
#guard coreRun "struct S { unsigned a : 3, b : 13; int c; };
  int main(void) { static struct S s = { .b = 77, .a = 2.5, .b = 300 }; return s.a * 1000 + s.b + s.c; }"
  == some 2300
-- the core program reads and stores bit-fields (§6.7.2.1p10, §6.3.1.3p3)
#guard coreRun "struct S { unsigned a : 3; int b : 4; }; struct S s;
  int main(void) { s.a = 5; s.b = -3; return s.a + s.b; }" == some 2
#guard coreRun "struct S { unsigned a : 3; int b : 4; int c; };
  int main(void) { struct S s; s.a = 9; s.b = 7; s.b++; s.c = 2; return s.a + s.b + s.c; }"
  == some (-5)

/-- The theorem applies: the elaborator gives a structure or union type
of the fragment at file scope, whose members may define types and use
the typedef names in scope, which the elaborator binds to the same types
(`TdOk`), the surface layout (`lpack`), with its bit-fields. -/
example (dm : DataModel) (hs : PSane dm) (n : Nat) (u : Bool) (tag : Option String)
    (members : List Ast.StructDecl) (σ σ1 : PEnv) (s s' : Elab.St) (t : CType)
    (h : FileTags dm σ s) (hdm : s.dm = dm) (hfile : s.ids.length ≤ 1) (htd : TdOk σ.tds s.ids)
    (hic : IceAgrees dm (PEnv.ofEcs σ.ecs) s) (hd : ldefine dm false σ u tag members = some σ1)
    (he : Elab.elabStruct (n + 1) u tag members s = .ok (t, s')) :
    ∃ c, t = .composite (if u then .union else .struct) c ∧
      σ1.stags (tagOf tag) = some ((if u then .union else .struct), c) ∧
      FileTags dm σ1 s' ∧ s'.bitFields = σ1.bits := by
  obtain ⟨c, ht, hst, hF, -⟩ := ldefine_elab hs n h.toP hdm hfile htd hic (.inl hd) he
  exact ⟨c, ht, hst, hF.toF, hF.bits⟩


/-! ## Several declarators in one declaration (`Ast.splitUnit`, §6.7p1, §6.7.2.1p1) -/

-- at file scope and in blocks, with initializers that use the identifiers
-- declared before them (§6.2.1p7)
#guard lobjsOf "int x = 1, *p = &x, a[2]; int main(void) { return *p + a[1]; }"
  == some [("x", true), ("p", true), ("a", false)]
#guard lunitOf "int main(void) { int x = 1, *p = &x, a[2]; a[0] = *p; return a[0]; }"
  == some ["main"]
#guard coreRun "int main(void) { int x = 1, *p = &x, a[2]; a[0] = *p + 1; return a[0] + x; }"
  == some 3
#guard coreRun "int x = 1, *p = &x, a[2] = {5, 6}; int main(void) { return *p + a[1]; }" == some 7
-- members declared together, at file scope and in blocks
#guard lunitOf "struct P { int x, y; }; int main(void) { struct P p = {1, 2}; return p.y; }"
  == some ["main"]
#guard lunitOf "int main(void) { struct P { int x, y, *q; } p = {1, 2, 0}, r; r = p;
  return r.x + p.y; }" == some ["main"]
#guard coreRun "int main(void) { struct P { int x, y, *q; } p = {1, 2, 0}, r; r = p;
  return r.x + p.y; }" == some 3
-- the type a declaration defines is the type of each of its declarators
#guard lobjsOf "struct S { long a, b; } s = {1, 2}, t; int main(void) { t = s; return t.b; }"
  == some [("s", true), ("t", false)]
#guard coreRun "struct S { long a, b; } s = {1, 2}, t; int main(void) { t = s; return t.b; }"
  == some 2
-- typedef names declared together
#guard coreRun "typedef int T, *PT; int main(void) { T x = 2; PT p = &x; return *p; }" == some 2
-- a declaration that is kept whole: a typedef name the declaration hides
-- (§6.2.1p4), a type without a tag (§6.7.2.3p5)
#guard (Ast.splitDecl (.decl [.typedefName "T"] [⟨.mk [] (.ident "T"), none⟩,
  ⟨.mk [] (.ident "U"), none⟩])).length == 1
-- a type without a tag whose declarators define one too, which
-- `Elab.anonTag` would name (§6.7.2.3p5)
#guard (Ast.splitDecl (.decl [.su false none []] [⟨.mk [] (.array (.ident "a") []
  (some (.sizeofT (.mk [.su false none []] (.mk [] .none))))), none⟩,
  ⟨.mk [] (.ident "b"), none⟩])).length == 1
#guard coreRun "struct { int a; } x[sizeof(struct { long b; long c; })], y;
  int main(void) { return sizeof(y); }" == some 4
#guard coreRun "int main(void) { struct { int a; } x = {sizeof((struct { long b; long c; }){1, 2})}, y;
  return sizeof(y) + x.a; }" == some 20
-- but split otherwise: a structure or union type without a tag by
-- `Elab.anonTag`, an enumeration without a tag by `int` (§6.7.2.2p4)
#guard (Ast.splitDecl (.decl [.su false none []] [⟨.mk [] (.ident "a"), none⟩,
  ⟨.mk [] (.ident "b"), none⟩])) matches
  [.decl [.su false none []] [_], .decl [.suRef false ".anon"] [_]]
#guard Elab.anonTag == ".anon"
-- the enumeration in a declaration of its own before them (`Ast.outDecl`)
#guard (Ast.splitDecl (.decl [.enum none [.mk "A" none] false] [⟨.mk [] (.ident "a"), none⟩,
  ⟨.mk [] (.ident "b"), none⟩])) matches
  [.decl [.enum none [_] false] [], .decl [.prim "int"] [_], .decl [.prim "int"] [_]]
-- untagged definitions with several declarators at file scope (§6.7p1,
-- §6.7.2.3p5), of objects and typedef names, and in member lists
def anonMulti : String := "struct { int a; } x, y = {4}, *p = &x;
union { int i; char c; } u, v[2];
enum { A, B, C } e, f = C;
typedef struct { long l; } T, *PT;
struct S { struct { int a; } m, n[2]; int z; } s;
int main(void) { x = y; p->a = p->a + 1; v[1].i = 2; u = v[1]; e = B; T t = {3}; PT q = &t;
  s.n[1].a = 6; s.m = s.n[1];
  return x.a + u.i + e + f + (int)q->l + s.m.a; }"
#guard lunitOf anonMulti == some ["main"]
#guard coreRun anonMulti == some 19
#guard (Ast.splitDecl (.decl [.su false (some "S") []] [⟨.mk [] (.ident "a"), none⟩,
  ⟨.mk [] (.ident "b"), none⟩])).length == 2
#guard coreRun "typedef int T; int main(void) { T T = 3, U = T; return U; }" == some 3

-- the core program stores through the elaborator's one object: the value
-- of the assignment is the bit-field's after it (§6.5.16p3), and the
-- other bit-fields of the byte keep theirs
#guard coreRun "struct S { unsigned a : 3; int b : 4; }; struct S s;
  int main(void) { int x = (s.a = 13); s.b = -2; int y = (s.b = 9); return x * 100 + y * 10 + s.a; }"
  == some (500 - 70 + 5)
#guard coreRun "struct S { unsigned a : 3; int b : 4; } s, t;
  int main(void) { s.a = t.a = 7; t.b = s.a - 9; return s.a + t.a + t.b; }" == some 12

/-! ### Bit-fields in expressions (§6.3.2.1p2, §6.5.16.1p2) -/

/-- `struct B { unsigned a : 3; int b : 4; int c; }`, as the psABI lays
it out: `a` and `b` in the byte `.bf0`. -/
def tagsB : TypeEnv :=
  let d : CompositeDef := { kind := .struct, tag := "B", members :=
    [⟨".bf0", .array (.int .uchar) 1⟩, ⟨"c", .int .int⟩] }
  (TypeEnv.define dm [] d).getD []

/-- `struct B g = {5, -3, 7};`, `struct B *pg = &g;` and the
elaborator's own objects, `.scratch` and `.place`. -/
def bm : Mem × Pointer × Pointer × Pointer × Pointer :=
  match (Mem.empty 64).alloc .object 8 4 false (Mem.encodeInt 4 109 ++ Mem.encodeInt 4 7) with
  | some (m, id) =>
    let pg : Pointer := ⟨.alloc id, (m.allocs.getD id default).base⟩
    match m.alloc .object 8 8 false (Mem.encodePtr 8 pg) with
    | some (m, id') =>
      let ppg : Pointer := ⟨.alloc id', (m.allocs.getD id' default).base⟩
      match m.alloc .object 8 8 false (Mem.encodeInt 8 0) with
      | some (m, i) =>
        let ps : Pointer := ⟨.alloc i, (m.allocs.getD i default).base⟩
        match m.alloc .object 8 8 false (Mem.encodeInt 8 0) with
        | some (m, i) => (m, pg, ppg, ps, ⟨.alloc i, (m.allocs.getD i default).base⟩)
        | none => (m, pg, ppg, ps, Pointer.null)
      | none => (m, pg, ppg, Pointer.null, Pointer.null)
    | none => (m, pg, Pointer.null, Pointer.null, Pointer.null)
  | none => (Mem.empty 64, Pointer.null, Pointer.null, Pointer.null, Pointer.null)

def σB (scratch : Bool := true) (place : Bool := scratch) : PEnv where
  ids y :=
    if y == "g" then some (.obj (.composite .struct "B") {} bm.2.1)
    else if y == "pg" then some (.obj (.pointer {} (.composite .struct "B")) {} bm.2.2.1)
    else if y == ".scratch" && scratch then some (.obj (.int .ullong) {} bm.2.2.2.1)
    else if y == ".place" && place then some (.obj (.pointer {} .void) {} bm.2.2.2.2)
    else none
  tags := tagsB
  bits := [((.struct, "B"), [⟨"a", ".bf0", 0, 3, .uint, 0⟩, ⟨"b", ".bf0", 3, 4, .int, 0⟩])]

def g' : Ast.Expr := .ident "g"
def pg' : Ast.Expr := .ident "pg"
def setB (l r : Ast.Expr) : Ast.Expr := .assign "=" l r

/-- The value of `e`, then that of `r` in the memory after it. -/
def bval (e r : Ast.Expr) (σ : PEnv := σB) : Option (Int × Int) :=
  match qval dm σ bm.1 e with
  | .ok (w, m', _) =>
    match qval dm σ m' r with
    | .ok (.int y, _, _) => some (w.toInt, y)
    | _ => none
  | _ => none

/-- Whether `e` is undefined for two unsequenced accesses (§6.5p2). -/
def bunseq (e : Ast.Expr) : Bool :=
  match qval dm σB bm.1 e with
  | .error .unseq => true
  | _ => false

-- a bit-field is read with its type, promoted (§6.3.1.1p2), the value of its bits
#guard qty dm (σB) (mem g' "a") matches some (.rv (.int .int))
#guard bval (mem g' "a") (mem g' "c") == some ((5, 7))
#guard bval (mem g' "b") (mem g' "c") == some ((-3, 7))
#guard bval (arw pg' "b") (arw pg' "a") == some ((-3, 5))
-- `&` of a bit-field is not C (§6.5.3.2p1)
#guard (qty dm (σB) (.unary "&" (mem g' "a"))).isNone
-- a store converts the value to the bit-field's type (§6.3.1.3p2) and
-- gives the value of the bit-field after it (§6.5.16p3); the other
-- bit-field in the byte keeps its value
#guard qty dm (σB) (setB (mem g' "a") (c 13)) matches some (.rv (.int .int))
#guard bval (setB (mem g' "a") (c 13)) (mem g' "a") == some ((5, 5))
#guard bval (setB (mem g' "a") (c 13)) (mem g' "b") == some ((5, -3))
#guard bval (setB (mem g' "b") (c 6)) (mem g' "a") == some ((6, 5))
#guard bval (setB (mem g' "b") (c 6)) (mem g' "b") == some ((6, 6))
-- two unsequenced stores to a bit-field, or a store and a read of it, are
-- undefined (§6.5p2); another one in the same byte is another object
#guard bunseq (bin .add (setB (mem g' "a") (c 1)) (setB (mem g' "a") (c 2)))
#guard bunseq (bin .add (setB (mem g' "b") (c 1)) (mem g' "b"))
#guard bval (bin .add (setB (mem g' "a") (c 1)) (setB (mem g' "b") (c 2))) (mem g' "b") == some ((3, 2))
#guard bval (bin .add (setB (mem g' "a") (c 1)) (setB (mem g' "b") (c 2))) (mem g' "a") == some ((3, 1))
#guard bval (bin .add (setB (mem g' "a") (c 1)) (mem g' "b")) (mem g' "a") == some ((-2, 1))
#guard bval (setB (mem g' "a") (setB (mem g' "b") (c 5))) (mem g' "b") == some ((5, 5))
#guard !bunseq (bin .add (setB (mem g' "a") (c 1)) (mem g' "c"))
#guard bval (bin .add (setB (mem g' "a") (c 1)) (mem g' "c")) (mem g' "a") == some ((8, 1))
-- compound assignment (§6.5.16.2p3) and prefix `++`/`--` (§6.5.3.1p2):
-- the value of the bit-field, promoted, and the operand, converted to
-- the bit-field's type
#guard qty dm (σB) (.assign "+=" (mem g' "a") (c 1)) matches some (.rv (.int .int))
#guard bval (.assign "+=" (mem g' "a") (c 1)) (mem g' "a") == some ((6, 6))
#guard bval (.assign "+=" (mem g' "a") (c 4)) (mem g' "a") == some ((1, 1))
#guard bval (.assign "-=" (mem g' "b") (c 6)) (mem g' "b") == some ((7, 7))
#guard bval (.assign "<<=" (mem g' "a") (c 1)) (mem g' "b") == some ((2, -3))
#guard bval (.prefix false (mem g' "a")) (mem g' "a") == some ((6, 6))
#guard bval (.prefix true (mem g' "b")) (mem g' "b") == some ((-4, -4))
#guard bunseq (bin .add (.assign "+=" (mem g' "a") (c 1)) (mem g' "a"))
#guard bunseq (bin .add (.prefix false (mem g' "b")) (setB (mem g' "b") (c 2)))
#guard bval (bin .add (.assign "+=" (mem g' "a") (c 1)) (mem g' "b")) (mem g' "a") == some ((3, 6))
#guard bval (bin .add (.prefix false (mem g' "a")) (setB (mem g' "b") (c 2))) (mem g' "b") == some ((8, 2))
#guard !bunseq (bin .add (.assign "+=" (mem g' "a") (c 1)) (mem g' "c"))
-- postfix `++`/`--` (§6.5.2.4p2): the value before, promoted; the
-- bit-field after it holds the value plus or minus 1, converted
#guard qty dm (σB) (.postfix false (mem g' "a")) matches some (.rv (.int .int))
#guard bval (.postfix false (mem g' "a")) (mem g' "a") == some ((5, 6))
#guard bval (.postfix true (mem g' "b")) (mem g' "b") == some ((-3, -4))
#guard bval (.postfix true (mem g' "b")) (mem g' "a") == some ((-3, 5))
#guard bunseq (bin .add (.postfix false (mem g' "a")) (mem g' "a"))
#guard bval (bin .add (.postfix false (mem g' "a")) (mem g' "b")) (mem g' "a") == some ((2, 6))
#guard !bunseq (bin .add (.postfix false (mem g' "a")) (mem g' "c"))
-- through a pointer (§6.5.2.3p4): the right operand first, then the pointer,
-- once (§6.5.16p3)
#guard qty dm (σB) (setB (arw pg' "a") (c 1)) matches some (.rv (.int .int))
#guard bval (setB (arw pg' "a") (c 13)) (mem g' "a") == some ((5, 5))
#guard bval (setB (arw pg' "b") (c 6)) (mem g' "a") == some ((6, 5))
#guard bval (.assign "+=" (arw pg' "a") (c 1)) (mem g' "a") == some ((6, 6))
#guard bval (.assign "<<=" (arw pg' "a") (c 1)) (mem g' "b") == some ((2, -3))
#guard bval (.prefix true (arw pg' "b")) (mem g' "b") == some ((-4, -4))
#guard bval (.postfix false (arw pg' "a")) (mem g' "a") == some ((5, 6))
#guard bval (.postfix true (arw pg' "b")) (arw pg' "b") == some ((-3, -4))
#guard bunseq (bin .add (setB (arw pg' "a") (c 1)) (mem g' "a"))
#guard bunseq (bin .add (.postfix false (arw pg' "a")) (arw pg' "a"))
#guard bval (bin .add (setB (arw pg' "a") (c 1)) (mem g' "b")) (mem g' "a") == some ((-2, 1))
#guard bval (bin .add (.postfix false (arw pg' "a")) (arw pg' "b")) (mem g' "a") == some ((2, 6))
#guard !bunseq (bin .add (.assign "+=" (arw pg' "a") (c 1)) (mem g' "c"))
-- not yet of the fragment: a store where the elaborator's object is not
-- in scope
#guard (qty dm (σB false) (setB (mem g' "a") (c 1))).isNone
#guard (qty dm (σB false) (.assign "+=" (mem g' "a") (c 1))).isNone
#guard (qty dm (σB false) (.postfix false (mem g' "a"))).isNone
#guard (qty dm (σB false) (setB (arw pg' "a") (c 1))).isNone
-- the object for the address is needed only through a pointer
#guard (qty dm (σB true false) (setB (mem g' "a") (c 1))).isSome
#guard (qty dm (σB true false) (setB (arw pg' "a") (c 1))).isNone
#guard (qty dm (σB true false) (.prefix true (arw pg' "a"))).isNone
#guard (qty dm (σB true false) (.postfix true (arw pg' "a"))).isNone
#guard (qty dm (σB true false) (arw pg' "a")).isSome
/-! ## Objects declared more than once at file scope (§6.2.2p2, §6.9.2) -/

/-- The types of the objects `lunit` reads from a source text. -/
def ltysOf (src : String) : Option (List CType) :=
  (lunitIn (fun _ => default) src).map fun r => r.2.map (·.ty)

-- tentative definitions and a definition: one object, defined by it (§6.9.2p2)
#guard lobjsOf "int x; int x = 3; int x; int main(void) { return x - 3; }" == some [("x", true)]
#guard coreRun "int x; int x = 3; int x; int main(void) { return x - 3; }" == some 0
-- only tentative definitions: as if with the initializer 0 (§6.9.2p2)
#guard lobjsOf "int x; int x; int main(void) { return x; }" == some [("x", false)]
-- `extern`, then the definition (§6.2.2p4, §6.9.2p1)
#guard lobjsOf "extern int y; int y = 2; int main(void) { return y - 2; }" == some [("y", true)]
#guard coreRun "extern int y; int y = 2; int main(void) { return y - 2; }" == some 0
#guard lobjsOf "int y = 2; extern int y; int main(void) { return y - 2; }" == some [("y", true)]
#guard lobjsOf "extern int y; int y; int main(void) { return y; }" == some [("y", false)]
-- a function before the definition sees the declaration with `extern`
#guard lobjsOf "extern int y; int f(void) { return y; } int y = 2; int main(void) { return f() - 2; }"
  == some [("y", true)]
#guard coreRun "extern int y; int f(void) { return y; } int y = 2; int main(void) { return f() - 2; }"
  == some 0
-- the composite type (§6.2.7p3): the array of known size
#guard ltysOf "int a[]; int a[3]; int main(void) { return a[2]; }" == some [.array (.int .int) 3]
#guard coreRun "int a[]; int a[3]; int main(void) { a[2] = 4; return a[2]; }" == some 4
#guard ltysOf "int a[3]; int a[]; int main(void) { return a[2]; }" == some [.array (.int .int) 3]
#guard ltysOf "int a[]; int a[] = {1, 2}; int main(void) { return a[1] - 2; }"
  == some [.array (.int .int) 2]
#guard ltysOf "int a[] = {1, 2}; extern int a[]; int main(void) { return a[1] - 2; }"
  == some [.array (.int .int) 2]
#guard coreRun "int a[]; int a[] = {1, 2}; int main(void) { return a[1] - 2; }" == some 0
-- an array of unknown size only tentatively defined has one element (§6.9.2p2, EXAMPLE 2 of
-- §6.9.2p5)
#guard ltysOf "int a[]; int main(void) { return 0; }" == some [.array (.int .int) 1]
#guard coreRun "int a[]; int main(void) { a[0] = 5; return a[0]; }" == some 5
-- before the end of the unit its type is incomplete (§6.2.5p22): an expression may use it where the size does not matter, for then
-- `Ast.dimUnit` writes the size in the first declaration
#guard ltysOf "int a[]; int main(void) { return a[0]; }" == some [.array (.int .int) 1]
#guard ltysOf "int a[]; int main(void) { return (&a)[0][0]; }" == none
#guard ltysOf "int a[]; int main(void) { return sizeof a; }" == none
-- an object declared with `extern` only is not defined by the unit (§6.9p5): the
-- semantics leaves it out, and the unit may not use it
#guard lobjsOf "extern int z; int main(void) { return 0; }" == some []
#guard coreRun "extern int z; int main(void) { return 0; }" == some 0
#guard lobjsOf "extern int z; int x = 1; extern const long w[]; int main(void) { return x - 1; }"
  == some [("x", true)]
#guard coreRun "extern int z; int x = 1; extern const long w[]; int main(void) { return x - 1; }"
  == some 0
#guard coreRun "int f(void) { return 2; } extern int z; int main(void) { return f() - 2; }"
  == some 0
#guard lobjsOf "extern int z; int main(void) { return z; }" == none
#guard coreRun "extern int z; int main(void) { return z; }" == none
#guard lobjsOf "extern int z; int f(void) { return z; } int main(void) { return 0; }" == none
-- the identifier is not declared again as something else (§6.7p3, §6.2.2p7)
#guard lobjsOf "extern int z; int z(void); int main(void) { return 0; }" == none
#guard lobjsOf "extern int z; typedef int z; int main(void) { return 0; }" == none
#guard lobjsOf "extern int z; enum { z }; int main(void) { return 0; }" == none
#guard lobjsOf "extern int z; int z(void) { return 0; } int main(void) { return 0; }" == none
#guard lobjsOf "extern int z; int main(void) { int z = 0; return z; }" == some []
-- declared with `extern` again, of the same type, and never defined: the
-- same object (§6.2.2p4), which the unit still does not define (§6.9p5)
#guard lobjsOf "extern int z; extern int z; int main(void) { return 0; }" == some []
#guard coreRun "extern int z; extern int z; int main(void) { return 0; }" == some 0
#guard lobjsOf "extern int z; extern const long w[]; int x = 1; extern int z;
  extern const long w[]; int f(void) { return x; } extern int z; int main(void) { return f() - 1; }"
  == some [("x", true)]
#guard coreRun "extern int z; extern const long w[]; int x = 1; extern int z;
  extern const long w[]; int f(void) { return x; } extern int z; int main(void) { return f() - 1; }"
  == some 0
-- and with several declarators
#guard lobjsOf "extern int z, z; int main(void) { return 0; }" == some []
-- but not used, of another type (§6.7p4), or defined after
#guard lobjsOf "extern int z; extern int z; int main(void) { return z; }" == none
#guard lobjsOf "extern int z; extern long z; int main(void) { return 0; }" == none
#guard coreRun "extern int z; extern long z; int main(void) { return 0; }" == none
#guard lobjsOf "extern int z; extern const int z; int main(void) { return 0; }" == none
#guard lobjsOf "extern int z; extern int z; int z = 3; int main(void) { return z - 3; }"
  == some [("z", true)]
#guard coreRun "extern int z; extern int z; int z = 3; int main(void) { return z - 3; }" == some 0
-- incompatible types (§6.7p4, §6.2.7p1), qualifications (§6.7.3p10), two
-- definitions (§6.9p5), an object and a function (§6.7p3)
#guard lobjsOf "int x; long x; int main(void) { return 0; }" == none
#guard lobjsOf "int x; const int x; int main(void) { return 0; }" == none
#guard lobjsOf "int a[2]; int a[3]; int main(void) { return 0; }" == none
#guard lobjsOf "int x = 1; int x = 1; int main(void) { return 0; }" == none
#guard lobjsOf "int f(void); int f; int main(void) { return 0; }" == none
#guard lobjsOf "int x; int x(void); int main(void) { return 0; }" == none
-- the object is in scope in the initializer of its definition (§6.2.1p7),
-- and in the declarations after one
#guard lobjsOf "int x; int *p = &x; int x = 1; int main(void) { return *p - 1; }"
  == some [("x", true), ("p", true)]
#guard coreRun "int x; int *p = &x; int x = 1; int main(void) { return *p - 1; }" == some 0
#guard lobjsOf "int a[2]; int *p = a; int a[] = {1, 2}; int main(void) { return *p - 1; }"
  == some [("a", true), ("p", true)]
#guard coreRun "int a[2]; int *p = a; int a[] = {1, 2}; int main(void) { return *p - 1; }"
  == some 0
/-! ### Enumeration constants (§6.7.2.2) -/

-- the values: given, or the one before plus 1, from 0 (§6.7.2.2p3)
#guard ((lenumerators Target.rv64.dataModel { ids := fun _ => none }
  [.mk "A" none, .mk "B" (some (.const (.int 5 .int))), .mk "C" none] 0).map
    fun σ => [enumOf (σ.ids "A"), enumOf (σ.ids "B"), enumOf (σ.ids "C")]) ==
  some [some 0, some 5, some 6]
-- an enumerator is in scope just after it (§6.2.1p7)
#guard ((lenumerators Target.rv64.dataModel { ids := fun _ => none }
  [.mk "A" (some (.const (.int 3 .int))), .mk "B" (some (.binary .mul (.ident "A")
    (.const (.int 2 .int)))), .mk "C" none] 0).map fun σ => enumOf (σ.ids "C")) == some (some 7)
-- a value not representable as an int (§6.7.2.2p2)
#guard (lenumerators Target.rv64.dataModel { ids := fun _ => none }
  [.mk "A" (some (.const (.int 2147483647 .int))), .mk "B" none] 0).isNone
-- at file scope
#guard lunitOf "enum { A, B = 5, C }; int main(void) { return A + B + C; }" == some ["main"]
#guard coreRun "enum { A, B = 5, C }; int main(void) { return A + B + C; }" == some 11
-- at file scope an enumerator is no identifier declared before it (§6.7p3)
#guard lunitOf "int A; enum { A }; int main(void) { return 0; }" == none
#guard lunitOf "enum { A }; enum { A }; int main(void) { return 0; }" == none
#guard lunitOf "enum { A = 3, B = A * 2, C }; int main(void) { return C; }" == some ["main"]
#guard coreRun "enum { A = 3, B = A * 2, C }; int main(void) { return C; }" == some 7
#guard lobjsOf "enum { N = 4 }; int g = N; int main(void) { return g; }" == some [("g", true)]
#guard coreRun "enum { N = 4 }; int g = N; int main(void) { return g; }" == some 4
#guard lunitOf "enum { A = 2147483647, B }; int main(void) { return 0; }" == none
#guard coreRun "enum { A = 2147483647, B }; int main(void) { return 0; }" == none
-- in a block, where an enumerator hides a declaration of an enclosing
-- scope (§6.2.1p4)
#guard lunitOf "int main(void) { enum { A = 2, B }; int x = B; return x * A; }" == some ["main"]
#guard coreRun "int main(void) { enum { A = 2, B }; int x = B; return x * A; }" == some 6
#guard lunitOf "enum { A = 1 }; int main(void) { int r = A; { enum { A = 7 }; r = r + A; }
  return r + A; }" == some ["main"]
#guard coreRun "enum { A = 1 }; int main(void) { int r = A; { enum { A = 7 }; r = r + A; }
  return r + A; }" == some 9
#guard lunitOf "int f(int A) { enum { B = 3 }; return A + B; } int main(void) { return f(1); }"
  == some ["f", "main"]
-- in a `case` label, an integer constant expression (§6.6p6, §6.8.4.2p3)
#guard lunitOf "int main(void) { enum { A }; switch (0) { case A: return 1; } return 0; }"
  == some ["main"]
#guard coreRun "int main(void) { enum { A }; switch (0) { case A: return 1; } return 0; }"
  == some 1
#guard lunitOf "enum { A = 1, B }; int f(int x) { switch (x) { case A: return 10;
  case B + 1: return 30; default: return 0; } } int main(void) { return f(3); }"
  == some ["f", "main"]
#guard coreRun "enum { A = 1, B }; int f(int x) { switch (x) { case A: return 10;
  case B + 1: return 30; default: return 0; } } int main(void) { return f(3); }" == some 30
-- declared in the body of the `switch`, before the label (§6.2.1p7)
#guard lunitOf "int main(void) { switch (2) { enum { A, B, C }; case C: return 5; } return 0; }"
  == some ["main"]
#guard coreRun "int main(void) { switch (2) { enum { A, B, C }; case C: return 5; } return 0; }"
  == some 5
-- an object that hides the enumeration constant: not a constant (§6.2.1p4)
#guard lunitOf "enum { A }; int main(void) { switch (0) { int A; case A: return 1; } return 0; }"
  == none
-- the label of a `switch` with the enumeration constants of its scope
#guard hasLI Target.rv64.dataModel PEnv.noIds (.case .int 3)
  [.decl 0 (.decl [.enum none [.mk "A" (some (.const (.int 3 .int)))] false] []),
   .stmt 0 (.case (.ident "A") (.expr none))]
#guard !hasLI Target.rv64.dataModel (PEnv.ofEcs fun x => if x = "A" then some 3 else none) (.case .int 3)
  [.decl 0 (.decl [.prim "int"] [⟨.mk [] (.ident "A"), none⟩]),
   .stmt 0 (.case (.ident "A") (.expr none))]
-- in the size of an array (§6.7.6.2p1, §6.6p6), at file scope and in a block
#guard lunitOf "int g[3]; int main(void) { g[2] = 4; return g[2]; }" == some ["main"]
#guard lunitOf "enum { N = 3 }; int g[N]; int main(void) { g[2] = 4; return g[2]; }" == some ["main"]
#guard coreRun "enum { N = 3 }; int g[N]; int main(void) { g[2] = 4; return g[2]; }" == some 4
#guard lunitOf "int main(void) { enum { N = 2 }; int a[N + 1]; a[2] = 5; return a[2]; }"
  == some ["main"]
#guard coreRun "int main(void) { enum { N = 2 }; int a[N + 1]; a[2] = 5; return a[2]; }"
  == some 5
#guard lunitOf "enum { N = 2 }; int main(void) { int a[N]; a[1] = 1; { enum { N = 4 }; int b[N];
  b[3] = 2; return a[1] + b[3]; } }" == some ["main"]
#guard coreRun "enum { N = 2 }; int main(void) { int a[N]; a[1] = 1; { enum { N = 4 }; int b[N];
  b[3] = 2; return a[1] + b[3]; } }" == some 3
-- an object that hides the enumeration constant: not a constant (§6.2.1p4)
#guard lunitOf "enum { N = 2 }; int main(void) { int N = 1; int a[N]; return 0; }" == none
-- the types the block allocates follow the enumeration constants in scope
#guard blockTys Target.rv64.dataModel PEnv.noIds
  [.decl 0 (.decl [.enum none [.mk "N" (some (.const (.int 3 .int)))] false] []),
   .decl 0 (.decl [.prim "int"] [⟨.mk [] (.array (.ident "a") [] (some (.ident "N"))), none⟩])]
  == [.array (.int .int) 3]
-- in the size of an array declared with the definition of a structure
-- type in a block (§6.7.6.2p1, §6.6p6)
#guard lunitOf "int main(void) { enum { N = 2 }; struct S { int x; } a[N]; a[1].x = 3;
  return a[1].x; }" == some ["main"]
#guard coreRun "int main(void) { enum { N = 2 }; struct S { int x; } a[N]; a[1].x = 3;
  return a[1].x; }" == some 3
#guard lunitOf "int main(void) { enum { N = 2 }; struct { int x; } a[N + 1]; a[2].x = 4;
  return a[2].x; }" == some ["main"]
-- an object that hides the enumeration constant: not a constant (§6.2.1p4)
#guard lunitOf "enum { N = 2 }; int main(void) { int N = 1; struct S { int x; } a[N];
  return 0; }" == none
-- in the size of the array declarator of a parameter (§6.7.6.2p1,
-- §6.7.6.3p7), with the enumeration constants at file scope
#guard lunitOf "enum { N = 4 }; int f(int a[N]) { return a[1]; }
  int main(void) { int b[2] = {0, 7}; return f(b); }" == some ["f", "main"]
#guard coreRun "enum { N = 4 }; int f(int a[N]) { return a[1]; }
  int main(void) { int b[2] = {0, 7}; return f(b); }" == some 7
#guard lunitOf "enum { N = 0 }; int f(int a[N]) { return a[1]; }
  int main(void) { return 0; }" == none
-- in an array designator (§6.7.9p6, §6.6p6), in a block and at file scope
#guard lunitOf "int main(void) { enum { K = 2 }; int a[4] = {[K] = 5, [K + 1] = 6};
  return a[2] + a[3]; }" == some ["main"]
#guard coreRun "int main(void) { enum { K = 2 }; int a[4] = {[K] = 5, [K + 1] = 6};
  return a[2] + a[3]; }" == some 11
#guard lobjsOf "enum { K = 1 }; int g[3] = {[K] = 4}; int main(void) { return g[1]; }"
  == some [("g", true)]
#guard coreRun "enum { K = 1 }; int g[3] = {[K] = 4}; int main(void) { return g[1]; }" == some 4
-- the size of an array of unknown size it completes (§6.7.9p22)
#guard lobjTys "enum { K = 4 }; int a[] = {[K] = 1}; int main(void) { return a[4]; }"
  == some [("a", .array (.int .int) 5)]
#guard coreRun "enum { K = 4 }; int a[] = {[K] = 1}; int main(void) { return a[4]; }" == some 1
#guard lunitOf "int main(void) { enum { K = 3 }; int a[] = {1, [K] = 2}; return sizeof a; }"
  == some ["main"]
#guard coreRun "int main(void) { enum { K = 3 }; int a[] = {1, [K] = 2}; return sizeof a; }"
  == some 16
#guard lunitOf "int main(void) { enum { K = 3 }; int a[] = {1, [K] = 2}; return a[3] + a[0]; }"
  == some ["main"]
#guard coreRun "int main(void) { enum { K = 3 }; int a[] = {1, [K] = 2}; return a[3] + a[0]; }"
  == some 3
-- the identifier of the object declared hides the enumeration constant in
-- its initializer (§6.2.1p4, p7)
#guard lunitOf "enum { K = 1 }; int main(void) { int K[2] = {[K] = 1}; return 0; }" == none
#guard blockTys Target.rv64.dataModel PEnv.noIds
  [.decl 0 (.decl [.enum none [.mk "K" (some (.const (.int 3 .int)))] false] []),
   .decl 0 (.decl [.prim "int"] [⟨.mk [] (.array (.ident "a") [] none),
     some (.list [.mk [.index (.ident "K")] (.expr (.const (.int 1 .int)))] false)⟩])]
  == [.array (.int .int) 4]
-- tagged enumerations (§6.7.2.2, §6.7.2.3p6), at file scope and in a
-- block, and objects, parameters and return values of their types, which
-- are `int` (§6.7.2.2p4)
#guard lunitOf "enum E { A }; int main(void) { return A; }" == some ["main"]
#guard coreRun "enum E { A, B = 5 }; enum E g = B; int main(void) { return g; }" == some 5
#guard lunitOf "enum E { A, B = 5 }; enum E g = B; int main(void) { return g; }" == some ["main"]
#guard lunitOf "enum E { A, B = 5 }; enum E f(enum E e) { return e + 1; }
  int main(void) { const enum E x = B; return f(x); }" == some ["f", "main"]
#guard coreRun "enum E { A, B = 5 }; enum E f(enum E e) { return e + 1; }
  int main(void) { const enum E x = B; return f(x); }" == some 6
#guard lunitOf "int main(void) { enum E { A = 2, B }; enum E x = B; enum E *p = &x;
  return *p; }" == some ["main"]
#guard coreRun "int main(void) { enum E { A = 2, B }; enum E x = B; enum E *p = &x;
  return *p; }" == some 3
-- the definition of an enumeration type with declarators at file scope
-- (§6.7.2.3p6): the constants, then the objects, of the type `int`
-- (§6.7.2.2p4); a tagged type with several declarators is split
-- (§6.7.2.3p9)
#guard lunitOf "enum E { A, B } e; int main(void) { e = B; return e; }" == some ["main"]
#guard coreRun "enum E { A, B } e; int main(void) { e = B; return e; }" == some 1
#guard lobjsOf "enum { N = 3 } n = N; int main(void) { return n; }" == some [("n", true)]
#guard coreRun "enum { N = 3 } n = N; int main(void) { return n; }" == some 3
#guard coreRun "enum E { A, B = 4 } e = B, *p = &e, f; int main(void) { f = A; return *p + f; }"
  == some 4
#guard lobjsOf "enum E { A, B = 4 } e = B, *p = &e, f; int main(void) { return 0; }"
  == some [("e", true), ("p", true), ("f", false)]
#guard coreRun "enum { K = 2 } a[K]; int main(void) { a[1] = 7; return a[1] + sizeof a; }" == some 15
-- the constants are declared once (§6.7p3), and before the object
#guard lunitOf "int A; enum { A } e; int main(void) { return 0; }" == none
#guard lunitOf "enum { A } A; int main(void) { return 0; }" == none
-- a tag in a block hides a structure tag of an enclosing scope
-- (§6.2.1p4), and the type of the structure is back after the block
#guard lunitOf "struct E { int a; }; int main(void) { struct E s; s.a = 1;
  { enum E { X = 4 }; enum E y = X; s.a = s.a + y; } { struct E t; t.a = s.a; return t.a; } }"
  == some ["main"]
#guard coreRun "struct E { int a; }; int main(void) { struct E s; s.a = 1;
  { enum E { X = 4 }; enum E y = X; s.a = s.a + y; } { struct E t; t.a = s.a; return t.a; } }"
  == some 5
-- the structure tag hidden: `struct E` names no type in the block
#guard lunitOf "struct E { int a; }; int main(void) { { enum E { X }; struct E t; t.a = 1; }
  return 0; }" == none
-- `enum E` as a type specifier is `int` in these semantics: whether the
-- tag is that of an enumeration in scope (§6.7.2.3p2, p3) is the
-- elaborator's to check, which rejects these
#guard coreRun "struct E { int a; }; enum E x; int main(void) { return 0; }" == none
#guard coreRun "int main(void) { enum E x = 0; return x; }" == none
#guard coreRun "enum E { A }; struct E { int a; }; int main(void) { return 0; }" == none
#guard coreRun "enum E { A }; enum E { B }; int main(void) { return 0; }" == none
-- a declaration that declares nothing (§6.7p2): `enum E;` is not one of the fragment
#guard lunitOf "enum E { A }; enum E; int main(void) { return 0; }" == none

-- typedef names (§6.7.8): at file scope and in a block, for integer,
-- pointer, array, structure types, in declarations of objects and casts
#guard lunitOf "typedef int T; T g = 3; int main(void) { T x = 4; return g + x; }" == some ["main"]
#guard coreRun "typedef int T; T g = 3; int main(void) { T x = 4; return g + x; }" == some 7
#guard lobjsOf "typedef int T; T g = 3; int main(void) { return g; }" == some [("g", true)]
#guard lunitOf "typedef int *P; int main(void) { int a = 5; P p = &a; return *p; }" == some ["main"]
#guard coreRun "typedef int *P; int main(void) { int a = 5; P p = &a; return *p; }" == some 5
#guard lunitOf "typedef const int CI; int main(void) { CI x = 2; const CI *p = &x; return *p; }"
  == some ["main"]
#guard coreRun "typedef const int CI; int main(void) { CI x = 2; const CI *p = &x; return *p; }"
  == some 2
-- a `const` typedef name names a `const`-qualified type (§6.7.3p9)
#guard lunitOf "typedef const int CI; int main(void) { CI x = 2; x = 3; return x; }" == none
#guard lunitOf "typedef int A[3]; A g; int main(void) { A a; a[2] = 4; g[1] = 1; return a[2] + g[1]; }"
  == some ["main"]
#guard coreRun "typedef int A[3]; A g; int main(void) { A a; a[2] = 4; g[1] = 1; return a[2] + g[1]; }"
  == some 5
#guard lunitOf "typedef int A[2]; int main(void) { A b[3]; b[2][1] = 6; return b[2][1]; }"
  == some ["main"]
#guard coreRun "typedef int A[2]; int main(void) { A b[3]; b[2][1] = 6; return b[2][1]; }"
  == some 6
#guard lunitOf "struct S { int a; int b; }; typedef struct S T; T g;
  int main(void) { T s; s.a = 1; s.b = 2; g = s; return g.a + g.b; }" == some ["main"]
#guard coreRun "struct S { int a; int b; }; typedef struct S T; T g;
  int main(void) { T s; s.a = 1; s.b = 2; g = s; return g.a + g.b; }" == some 3
#guard lunitOf "struct S { int a; }; typedef struct S *P;
  int main(void) { struct S s; P p = &s; p->a = 8; return s.a; }" == some ["main"]
#guard coreRun "struct S { int a; }; typedef struct S *P;
  int main(void) { struct S s; P p = &s; p->a = 8; return s.a; }" == some 8
-- a typedef name for a typedef name, and in a cast
#guard lunitOf "typedef unsigned char U; typedef U V;
  int main(void) { int x = 300; V v = (V)x; return (U)v; }" == some ["main"]
#guard coreRun "typedef unsigned char U; typedef U V;
  int main(void) { int x = 300; V v = (V)x; return (U)v; }" == some 44
-- in a block: the typedef name is in scope to the end of the block (§6.2.1p4)
#guard lunitOf "int main(void) { typedef long L; L x = 6; { typedef int *L; int y = 1; L p = &y;
  x = x + *p; } return (int)x; }" == some ["main"]
#guard coreRun "int main(void) { typedef long L; L x = 6; { typedef int *L; int y = 1; L p = &y;
  x = x + *p; } return (int)x; }" == some 7
-- an object hides a typedef name, and a typedef name an object
#guard lunitOf "typedef int T; int main(void) { int T = 3; return T; }" == some ["main"]
#guard coreRun "typedef int T; int main(void) { int T = 3; return T; }" == some 3
#guard lunitOf "int x = 1; int main(void) { typedef int x; x y = 2; return y; }" == some ["main"]
#guard coreRun "int x = 1; int main(void) { typedef int x; x y = 2; return y; }" == some 2
-- in a block, a typedef name may be declared again only as the same type
-- (§6.7p3): the elaborator rejects the other redeclarations
#guard coreRun "int main(void) { typedef int T; typedef long T; return 0; }" == none
#guard coreRun "int main(void) { typedef int T; typedef const int T; return 0; }" == none
#guard coreRun "int main(void) { typedef int T; typedef int T; T x = 2; return x; }" == some 2
#guard lunitOf "int main(void) { typedef int T; typedef int T; T x = 2; return x; }" == some ["main"]
-- at file scope, an identifier declared before is not declared again as a
-- typedef name in the fragment
#guard lunitOf "int T; typedef int T; int main(void) { return 0; }" == none
-- typedef names in parameters, return types and declarations of
-- functions (§6.7.6.3); a parameter of an array type a typedef name
-- names is adjusted to a pointer to its element type (§6.7.6.3p7)
#guard lunitOf "typedef int T; int f(T x) { return x; } int main(void) { return f(1); }" == some ["f", "main"]
#guard coreRun "typedef int T; int f(T x) { return x; } int main(void) { return f(1); }" == some 1
#guard coreRun "typedef int T; T f(void) { return 1; } int main(void) { return f(); }" == some 1
#guard coreRun "typedef long *P; long f(P p) { return *p + 1; } int main(void) { long a = 4; return f(&a); }"
  == some 5
#guard coreRun "typedef int A[3]; int f(A a) { a[1] = 7; return a[0]; }
  int main(void) { int b[3] = {2, 0, 0}; int r = f(b); return r + b[1]; }" == some 9
#guard coreRun "typedef const int A[2]; int f(A a) { return a[1]; }
  int main(void) { int b[2] = {3, 4}; return f(b); }" == some 4
#guard coreRun "typedef int T; T f(T); int main(void) { return f(2); } T f(T x) { return x * 3; }" == some 6
#guard coreRun "typedef int A[2]; int f(A); int main(void) { int b[2] = {1, 5}; return f(b); }
  int f(int *p) { return p[1]; }" == some 5
#guard coreRun "struct S { int a; }; typedef struct S *P; int f(P p) { return p->a; }
  int main(void) { struct S s; s.a = 8; return f(&s); }" == some 8
-- a parameter of a `const`-qualified type; an array type returned is not
-- C (§6.7.6.3p1)
#guard lunitOf "typedef const int CI; int f(CI x) { return x; } int main(void) { return f(1); }" == some ["f", "main"]
#guard lunitOf "typedef int A[2]; A f(void); int main(void) { return 0; }" == none
-- a typedef declaration at file scope that defines a structure type, with
-- a tag or without (§6.7.8, §6.7.2.3p6); the tag and the typedef name are
-- in different name spaces (§6.2.3p1)
#guard lunitOf "typedef struct { int a; } T; int main(void) { T s; s.a = 1; return s.a; }" == some ["main"]
#guard coreRun "typedef struct { int a; } T; int main(void) { T s; s.a = 1; return s.a; }" == some 1
#guard coreRun "typedef struct S { int a; int b; } T; int main(void) { T s; struct S *p = &s; p->b = 3;
  return s.b; }" == some 3
#guard coreRun "typedef struct S { int a; } S; S g; int main(void) { g.a = 4; return g.a; }" == some 4
#guard coreRun "typedef union { int a; char c; } U; int f(U *p) { return p->a; }
  int main(void) { U u; u.a = 5; return f(&u); }" == some 5
#guard coreRun "typedef struct { int a; } T; typedef struct { int a; } V;
  int main(void) { T s; V v; s.a = 2; v.a = 3; return s.a + v.a; }" == some 5
#guard lunitOf "int T; typedef struct { int a; } T; int main(void) { return 0; }" == none
-- at file scope, a typedef name may be declared again as the same type,
-- and not as another (§6.7p3)
#guard coreRun "typedef int T; typedef int T; int main(void) { T x = 3; return x; }" == some 3
#guard coreRun "typedef struct S { int a; } T; typedef struct S T; int main(void) { T s; s.a = 2; return s.a; }"
  == some 2
#guard lunitOf "typedef int T; typedef long T; int main(void) { return 0; }" == none
#guard lunitOf "typedef int T; typedef const int T; int main(void) { return 0; }" == none
#guard lunitOf "typedef struct { int a; } T; typedef struct { int a; } T; int main(void) { return 0; }" == none
-- typedef names in the member declarations of a structure or union type
-- defined at file scope (§6.7.2.1p1, §6.7.8p3)
#guard coreRun "typedef int T; struct S { T a; T *p; };
  int main(void) { struct S s; T x = 2; s.a = 3; s.p = &x; return s.a + *s.p; }" == some 5
#guard coreRun "typedef int A[2]; struct S { A a; }; int main(void) { struct S s; s.a[1] = 4; return s.a[1]; }"
  == some 4
#guard coreRun "typedef struct { int a; } In; struct O { In i; int b; };
  int main(void) { struct O o; o.i.a = 1; o.b = 2; return o.i.a + o.b; }" == some 3
#guard coreRun "typedef unsigned U; struct S { U f : 3; }; int main(void) { struct S s; s.f = 9; return s.f; }"
  == some 1
#guard coreRun "typedef const int CI; typedef struct { CI a; int b; } T;
  int main(void) { T t; t.b = 6; return t.b; }" == some 6
-- a typedef name of an array type of unknown size (§6.7.6.2p4): a parameter
-- is a pointer (§6.7.6.3p7), and an initializer completes the type of the
-- object, not that of the name (§6.7.9p22)
#guard lunitOf "typedef int A[]; int main(void) { return 0; }" == some ["main"]
#guard coreRun "typedef int A[]; int f(A a) { return a[1]; } A g = { 1, 2 }; A h = { 3 };
  int main(void) { A x = { 4, 5, 6 }; return f(g) + f(x) + sizeof g / sizeof *g + sizeof h / sizeof *h; }" == some 10
-- the last member of a structure declared with it is a flexible array member
-- (§6.7.2.1p18)
#guard coreRun "typedef int A[]; struct S { int n; A a; };
  int main(void) { struct S s; s.n = 3; return s.n + (sizeof s == sizeof(int)); }" == some 4

-- anonymous structures and unions as members (§6.7.2.1p13, p19): their
-- members are members of the structure or union that contains them
#guard lunitOf "struct S { int a; union { int b; long c; }; } s;
  int main(void) { s.b = 3; s.a = 4; return s.b + s.a; }" == some ["main"]
#guard coreRun "struct S { int a; union { int b; long c; }; } s;
  int main(void) { s.b = 3; s.a = 4; return s.b + s.a; }" == some 7
#guard lunitOf "struct S { char a; struct { int b; char c; }; int d; };
  int main(void) { struct S s; struct S *p = &s; p->b = 1; p->c = 2; s.d = 3; return s.b + p->c + s.d; }"
  == some ["main"]
#guard coreRun "struct S { char a; struct { int b; char c; }; int d; };
  int main(void) { struct S s; struct S *p = &s; p->b = 1; p->c = 2; s.d = 3; return s.b + p->c + s.d; }"
  == some 6
#guard coreRun "struct S { char a; struct { int b; char c; }; int d; };
  int main(void) { return sizeof(struct S); }" == some 16
#guard coreRun "struct S { char a; union { char b; long c; }; };
  int main(void) { return sizeof(struct S) + _Alignof(struct S); }" == some 24
#guard lunitOf "union U { struct { int a; int b; }; long c; };
  int main(void) { union U u; u.a = 1; u.b = 2; return u.a + u.b; }" == some ["main"]
#guard coreRun "union U { struct { int a; int b; }; long c; };
  int main(void) { union U u; u.a = 1; u.b = 2; return u.a + u.b; }" == some 3
-- nested anonymous members
#guard lunitOf "struct S { int a; struct { union { int b; char c; }; int d; }; };
  int main(void) { struct S s; s.b = 5; s.d = 2; return s.b - s.d; }" == some ["main"]
#guard coreRun "struct S { int a; struct { union { int b; char c; }; int d; }; };
  int main(void) { struct S s; s.b = 5; s.d = 2; return s.b - s.d; }" == some 3
-- a `const` member of an anonymous structure is not modifiable (§6.3.2.1p1)
#guard lunitOf "struct S { int a; struct { const int b; int c; }; };
  int main(void) { struct S s; s.c = 1; return s.c; }" == some ["main"]
#guard lunitOf "struct S { int a; struct { const int b; int c; }; };
  int main(void) { struct S s; s.b = 1; return 0; }" == none
-- the names of the members, those of anonymous members among them, are
-- distinct (§6.7.2.1p13, §6.2.3p1)
#guard lunitOf "struct S { int a; union { int a; long c; }; }; int main(void) { return 0; }" == none
#guard lunitOf "struct S { union { int b; }; struct { int b; }; }; int main(void) { return 0; }" == none
-- a member declaration with a tag and no declarator declares no member
-- (§6.7.2.1p2)
#guard lunitOf "struct S { int a; struct T { int b; }; }; int main(void) { return 0; }" == none
-- not yet of the fragment: a bit-field reached through an anonymous member
#guard lunitOf "struct S { struct { unsigned f : 3; }; };
  int main(void) { struct S s; s.f = 1; return s.f; }" == none

/-! ## Types defined in member lists in a block (§6.2.1p4, §6.7.2.1, §6.7.2.3) -/

/-- The theorem applies: the elaborator gives a structure or union type
defined in a block, whose members may define types themselves, the types
the surface semantics has, and the agreement of the block after it. -/
example (dm : DataModel) (hs : PSane dm) (n : Nat) (u : Bool) (tag : Option String)
    (members : List Ast.StructDecl) (σ σ1 : PEnv) (s s' : Elab.St) (t : CType)
    (ctx : Ctx Stmt) (env : C.Env) (ha : PAgrees dm σ s ctx env) (hh : HereAg σ s)
    (hl2 : 2 ≤ s.ids.length) (hd : ldefine dm true σ u tag members = some σ1)
    (he : Elab.elabStruct (n + 1) u tag members s = .ok (t, s')) :
    ∃ c, t = .composite (if u then .union else .struct) c ∧
      σ1.stags (tagOf tag) = some ((if u then .union else .struct), c) ∧
      HereAg σ1 s' ∧ s'.bitFields = σ1.bits := by
  obtain ⟨c, ht, hst, -, hB, -⟩ := ldefine_elabB hs n (BlockTagsP.ofAgrees ha hh) ha.dm hl2 ha.tdef ha.ice.ofEcs hd he
  exact ⟨c, ht, hst, hB.here, hB.bits⟩

-- a structure type with a tag defined in a member list in a block: its
-- tag is in scope in the block after it (§6.2.1p4)
#guard lunitOf "int main(void) { struct S { struct T { int a; } t; int b; } s; struct T u;
  s.t.a = 1; s.b = 2; u.a = 3; return s.t.a + s.b + u.a; }" == some ["main"]
#guard coreRun "int main(void) { struct S { struct T { int a; } t; int b; } s; struct T u;
  s.t.a = 1; s.b = 2; u.a = 3; return s.t.a + s.b + u.a; }" == some 6
-- types without a tag defined in a member list in a block (§6.7.2.3p6),
-- nested twice
#guard coreRun "int main(void) { struct S { struct { int x; struct { char c; } in; } m; int b; } s;
  s.m.x = 4; s.m.in.c = 2; s.b = 1; return s.m.x + s.m.in.c + s.b + sizeof(struct S); }" == some 19
-- a tag defined in a member list hides the tag of the enclosing scope
-- (§6.2.1p4)
#guard coreRun "struct T { int a; }; int main(void) { struct S { struct T { long b; char c; } t; } s;
  s.t.b = 7; return s.t.b + sizeof(struct T); }" == some 23
-- anonymous structures and unions as members in a block (§6.7.2.1p13)
#guard lunitOf "int main(void) { struct S { int a; union { int b; long c; }; } s;
  s.a = 1; s.b = 2; return s.a + s.b; }" == some ["main"]
#guard coreRun "int main(void) { struct S { int a; union { int b; long c; }; } s;
  s.a = 1; s.b = 2; return s.a + s.b + sizeof(struct S); }" == some 19
#guard coreRun "int main(void) { union U { struct { int a; int b; }; long c; } u;
  u.a = 1; u.b = 2; return u.a + u.b; }" == some 3
-- the names of the members, those of anonymous members among them, are
-- distinct (§6.7.2.1p13, §6.2.3p1)
#guard lunitOf "int main(void) { struct S { int a; union { int a; long c; }; } s; return 0; }" == none
-- a tag defined in a member list is declared in the block: a second
-- definition of it there is a redefinition (§6.7.2.3p1)
#guard lunitOf "int main(void) { struct S { struct T { int a; } t; } s; struct T { int b; } v;
  return 0; }" == none
#guard lunitOf "int main(void) { struct S { struct S { int a; } t; } s; return 0; }" == none
#guard lunitOf "int main(void) { struct S { unsigned f : 3; } s; s.f = 1; return s.f; }" == some ["main"]
-- not yet of the fragment: a definition in a member list of a tag the block
-- declares before
#guard lunitOf "int main(void) { struct T; struct S { struct T { int a; } t; } s; return 0; }" == none
-- `sizeof` and `_Alignof` (§6.5.3.4): of type names and of expressions,
-- values of type `size_t`; the operand of `sizeof` is not evaluated
#guard lunitOf "int main(void) { return sizeof(int) + sizeof(long) + _Alignof(short); }" == some ["main"]
#guard coreRun "int main(void) { return sizeof(int) + sizeof(long) + _Alignof(short); }" == some 14
#guard lunitOf "int a[10]; int main(void) { return sizeof a / sizeof a[0]; }" == some ["main"]
#guard coreRun "int a[10]; int main(void) { return sizeof a / sizeof a[0]; }" == some 10
#guard lunitOf "struct S { char a; int b; }; int main(void) { struct S s; struct S *p = &s;
  return sizeof(struct S) + _Alignof(struct S) + sizeof *p + sizeof p; }" == some ["main"]
#guard coreRun "struct S { char a; int b; }; int main(void) { struct S s; struct S *p = &s;
  return sizeof(struct S) + _Alignof(struct S) + sizeof *p + sizeof p; }" == some 28
#guard lunitOf "int main(void) { int x = 1; unsigned long n = sizeof(x++); return x + n; }"
  == some ["main"]
#guard coreRun "int main(void) { int x = 1; unsigned long n = sizeof(x++); return x + n; }" == some 5
#guard coreRun "int f(void); int main(void) { return sizeof f() + sizeof(char) + sizeof 'a'; }"
  == some 9
#guard lunitOf "typedef long L; int main(void) { char c; return sizeof(L) - sizeof c - sizeof(c + 1); }"
  == some ["main"]
#guard coreRun "typedef long L; int main(void) { char c; return sizeof(L) - sizeof c - sizeof(c + 1); }"
  == some 3
-- in integer constant expressions: array sizes, `case` labels and
-- enumeration constants (§6.6p6)
#guard lunitOf "int main(void) { char b[sizeof(long) + sizeof 1]; return sizeof b; }" == some ["main"]
#guard coreRun "int main(void) { char b[sizeof(long) + sizeof 1]; return sizeof b; }" == some 12
#guard lunitOf "int main(void) { switch (4) { case sizeof(int): return 1; default: return 0; } }"
  == some ["main"]
#guard coreRun "int main(void) { switch (4) { case sizeof(int): return 1; default: return 0; } }"
  == some 1
#guard lunitOf "enum { N = sizeof(short) * _Alignof(int *) }; int main(void) { return N; }" == some ["main"]
#guard coreRun "enum { N = sizeof(short) * _Alignof(int *) }; int main(void) { return N; }" == some 16
#guard lunitOf "long g[sizeof(int)]; int main(void) { return sizeof g; }" == some ["main"]
#guard coreRun "long g[sizeof(int)]; int main(void) { return sizeof g; }" == some 32
-- not of `sizeof`: a bit-field, a function, an incomplete type (§6.5.3.4p1)
#guard lunitOf "struct S { unsigned f : 3; }; int main(void) { struct S s; return sizeof s.f; }" == none
#guard lunitOf "int f(void) { return 0; } int main(void) { return sizeof f; }" == none
#guard lunitOf "struct T; int main(void) { return sizeof(struct T); }" == none
-- of a tagged type or an object in an integer constant expression
-- (§6.6p6)
#guard lunitOf "struct S { int a; }; int main(void) { char b[sizeof(struct S)]; return 0; }" == some ["main"]
#guard lunitOf "int main(void) { int a[3]; char b[sizeof a]; return 0; }" == some ["main"]

-- flexible array members (§6.7.2.1p18): the size is as if the array were
-- omitted, but for the padding its alignment asks; the other members are
-- accessed as usual
#guard lunitOf "struct S { int n; char a[]; }; int main(void) { return sizeof(struct S); }" == some ["main"]
#guard coreRun "struct S { int n; char a[]; }; int main(void) { return sizeof(struct S); }" == some 4
#guard lunitOf "struct S { char c; long a[]; }; int main(void) { return sizeof(struct S); }" == some ["main"]
#guard coreRun "struct S { char c; long a[]; }; int main(void) { return sizeof(struct S); }" == some 8
#guard lunitOf "struct S { char c; short s; char a[]; }; int main(void) { return sizeof(struct S); }" == some ["main"]
#guard coreRun "struct S { char c; short s; char a[]; }; int main(void) { return sizeof(struct S); }" == some 4
#guard lunitOf "struct S { int n; int a[]; }; struct S g; int main(void) { struct S *p = &g; g.n = 3; return p->n + sizeof g; }" == some ["main"]
#guard coreRun "struct S { int n; int a[]; }; struct S g; int main(void) { struct S *p = &g; g.n = 3; return p->n + sizeof g; }" == some 7
#guard lunitOf "struct S { int n; int a[]; }; int main(void) { struct S s; s.n = 2; return s.n; }" == some ["main"]
#guard coreRun "struct S { int n; int a[]; }; int main(void) { struct S s; s.n = 2; return s.n; }" == some 2
-- a union may have a member of such a structure (§6.7.2.1p3)
#guard lunitOf "struct S { int n; int a[]; }; union U { struct S s; long x; }; int main(void) { return sizeof(union U); }" == some ["main"]
#guard coreRun "struct S { int n; int a[]; }; union U { struct S s; long x; }; int main(void) { return sizeof(union U); }" == some 8
-- (the flexible array member itself: see below); not of the fragment: the
-- definition in a block
#guard lunitOf "int main(void) { struct S { int n; int a[]; }; return sizeof(struct S); }" == none
#guard coreRun "int main(void) { struct S { int n; int a[]; }; return sizeof(struct S); }" == some 4
-- §6.7.2.1p18: the last member, with another named member, of a structure
#guard lunitOf "struct S { int a[]; int n; }; int main(void) { return 0; }" == none
#guard coreRun "struct S { int a[]; int n; }; int main(void) { return 0; }" == none
#guard lunitOf "struct S { int a[]; }; int main(void) { return 0; }" == none
#guard coreRun "struct S { int a[]; }; int main(void) { return 0; }" == none
#guard lunitOf "union U { int n; int a[]; }; int main(void) { return 0; }" == none
#guard coreRun "union U { int n; int a[]; }; int main(void) { return 0; }" == none
-- §6.7.2.1p3: not a member of a structure, nor an element of an array
#guard lunitOf "struct S { int n; int a[]; }; struct T { struct S s; int x; }; int main(void) { return 0; }" == none
#guard coreRun "struct S { int n; int a[]; }; struct T { struct S s; int x; }; int main(void) { return 0; }" == none
#guard lunitOf "struct S { int n; int a[]; }; union U { struct S s; int x; }; struct T { union U u; int x; }; int main(void) { return 0; }" == none
#guard coreRun "struct S { int n; int a[]; }; union U { struct S s; int x; }; struct T { union U u; int x; }; int main(void) { return 0; }" == none
#guard lunitOf "struct S { int n; int a[]; }; struct T { int x; struct S s[2]; }; int main(void) { return 0; }" == none
#guard coreRun "struct S { int n; int a[]; }; struct T { int x; struct S s[2]; }; int main(void) { return 0; }" == none
#guard coreRun "struct S { int n; int a[]; }; struct S g[2]; int main(void) { return 0; }" == none
-- §6.7.2.1p3: no object is an array of structures with a flexible array
-- member, or of unions with a member of such a type
#guard lunitOf "struct S { int n; int a[]; }; struct S g[2]; int main(void) { return 0; }" == none
#guard lunitOf "struct S { int n; int a[]; }; int main(void) { struct S s[2]; return 0; }" == none
#guard coreRun "struct S { int n; int a[]; }; int main(void) { struct S s[2]; return 0; }" == none
#guard lunitOf "struct S { int n; int a[]; }; struct S g[2][3]; int main(void) { return 0; }" == none
#guard coreRun "struct S { int n; int a[]; }; struct S g[2][3]; int main(void) { return 0; }" == none
#guard lunitOf "struct S { int n; int a[]; }; union U { struct S s; int x; }; union U g[2]; int main(void) { return 0; }" == none
#guard coreRun "struct S { int n; int a[]; }; union U { struct S s; int x; }; union U g[2]; int main(void) { return 0; }" == none
#guard lunitOf "struct S { int n; int a[]; }; union U { struct S s; int x; }; int main(void) { union U u[2]; return 0; }" == none
#guard coreRun "struct S { int n; int a[]; }; union U { struct S s; int x; }; int main(void) { union U u[2]; return 0; }" == none
-- but an object of such a union, and arrays of other structures
#guard lunitOf "struct S { int n; int a[]; }; union U { struct S s; int x; }; union U g; int main(void) { return sizeof g; }" == some ["main"]
#guard coreRun "struct S { int n; int a[]; }; union U { struct S s; int x; }; union U g; int main(void) { return sizeof g; }" == some 4
#guard lunitOf "struct S { int n; int a[]; }; struct T { int n; }; struct T g[2]; int main(void) { return sizeof g; }" == some ["main"]
#guard coreRun "struct S { int n; int a[]; }; struct T { int n; }; struct T g[2]; int main(void) { return sizeof g; }" == some 8


/-! ## Constraints the surface semantics checks itself (`lunitOk`, `lswOk`)

Each program below violates a constraint of C17 (or a "shall" of
§5.1.2.2.1p1); `lunit` rejects it, and so does the elaborator. -/

/-- Whether the elaborator accepts a source text. -/
def elabOk (src : String) : Bool :=
  match Id.run (safecc.Front.parseFile Target.rv64 (fun _ => (none : Option String)) "main.c"
      (src ++ "\n")) with
  | .ok tu => match Elab.elabUnit Target.rv64.dataModel tu with
    | .ok _ => true
    | .error _ => false
  | .error _ => false

/-- `lunit` and the elaborator both reject a source text. -/
def bothReject (src : String) : Bool := lunitOf src == none && !elabOk src

-- §6.8.1p2: `case` and `default` only in a `switch`
#guard bothReject "int main(void) { case 1: return 2; }"
#guard bothReject "int main(void) { default: return 0; }"
#guard bothReject "int main(void) { while (1) { case 1: return 2; } }"
#guard lunitOf "int main(void) { int x = 1; switch (x) { case 1: return 2; default: return 0; } }" ==
  some ["main"]
-- §6.8.6.3p1, §6.8.6.2p1: `break` in a loop or switch, `continue` in a loop
#guard bothReject "int main(void) { break; return 0; }"
#guard bothReject "int main(void) { continue; return 0; }"
#guard bothReject "int main(void) { int x = 0; switch (x) { case 0: continue; } return 0; }"
#guard lunitOf "int main(void) { int x = 0; while (x < 3) { switch (x) { case 1: x = 5; continue; default: break; } x++; if (x > 1) break; } return x; }" ==
  some ["main"]
#guard elabOk "int main(void) { int x = 0; while (x < 3) { switch (x) { case 1: x = 5; continue; default: break; } x++; if (x > 1) break; } return x; }"
-- §6.8.1p3: label names are unique in a function
#guard bothReject "int main(void) { a: ; a: return 0; }"
#guard bothReject "int main(void) { a: ; { a: return 0; } }"
-- §6.8.4.2p3: case values unique after conversion, at most one `default`
#guard bothReject "int main(void) { int x = 1; switch (x) { case 1: case 1: return 0; } return 1; }"
#guard bothReject "int main(void) { int x = 1; switch (x) { case 1: return 0; default: ; default: ; } return 1; }"
#guard bothReject "int main(void) { int x = 1; switch (x) { case 1: case 4294967297: return 0; } return 1; }"
#guard bothReject "enum { A = 1 }; int main(void) { int x = 1; switch (x) { case A: case 1: return 0; } return 1; }"
-- the labels of a nested `switch` are its own
#guard lunitOf "int main(void) { int x = 1; switch (x) { case 1: switch (x) { case 1: return 0; default: return 3; } default: return 2; } }" ==
  some ["main"]
#guard elabOk "int main(void) { int x = 1; switch (x) { case 1: switch (x) { case 1: return 0; default: return 3; } default: return 2; } }"
#guard lunitOf "int main(void) { long x = 1; switch (x) { case 1: case 4294967297: return 0; } return 1; }" ==
  some ["main"]
-- §6.8.6.1p1: a `goto` names a label of the function
#guard bothReject "int main(void) { goto L; return 0; }"
#guard bothReject "int f(void) { L: return 0; } int main(void) { goto L; return 0; }"
#guard lunitOf "int main(void) { goto L; L: return 0; }" == some ["main"]
-- §6.8.6.4p1: `return;` only in a `void` function, `return e;` only in another
#guard bothReject "int f(void) { return; } int main(void) { return 0; }"
#guard bothReject "void f(void) { return 1; } int main(void) { return 0; }"
#guard lunitOf "void f(void) { return; } int main(void) { f(); return 0; }" == some ["f", "main"]
-- §6.7.9p4, §6.6: the initializers of objects with static storage duration
-- are constant expressions
#guard bothReject "int x = 1; int y = x; int main(void) { return y; }"
#guard bothReject "int x = 1; int y = x + 1; int main(void) { return y; }"
#guard bothReject "int x = 1; int *p = &x; int *q = p; int main(void) { return 0; }"
#guard bothReject "int f(void) { return 1; } int y = f(); int main(void) { return y; }"
#guard bothReject "int x; int y = (x = 1); int main(void) { return y; }"
#guard bothReject "int x; int y = (1, 2); int main(void) { return y; }"
#guard bothReject "int x[2]; int y = x[1]; int main(void) { return y; }"
#guard bothReject "struct S { int a; } s; int y = s.a; int main(void) { return y; }"
#guard bothReject "int x = 1; int a[2] = { 1, x }; int main(void) { return a[0]; }"
-- address constants and arithmetic constant expressions
#guard lunitOf "int x = 1; int *p = &x; int a[3]; int *q = a + 1; int *r = &a[2];
  int n = sizeof(int) * 2 + 'a'; int z = -(3 << 2) / 2; int main(void) { return *p + n; }" ==
  some ["main"]
#guard elabOk "int x = 1; int *p = &x; int a[3]; int *q = a + 1; int *r = &a[2];
  int n = sizeof(int) * 2 + 'a'; int z = -(3 << 2) / 2; int main(void) { return *p + n; }"
#guard lunitOf "struct S { int a; int b; } s; int *pb = &s.b; int *np = 0;
  int *ip = (int *)0x1000; int main(void) { return *pb; }" == some ["main"]
#guard elabOk "struct S { int a; int b; } s; int *pb = &s.b; int *np = 0;
  int *ip = (int *)0x1000; int main(void) { return *pb; }"
-- §6.5.6p8: an address constant whose pointer arithmetic leaves its object, or
-- is on a pointer to no object, is undefined
#guard bothReject "int *ip = (int *)0x1000 + 1; int main(void) { return 0; }"
#guard bothReject "int *ip = (int *)0 + 1; int main(void) { return 0; }"
#guard bothReject "int *p = (int *)((char *)0 + 2); int main(void) { return 0; }"
#guard bothReject "int a[3]; int *p = a + 5; int main(void) { return 0; }"
#guard bothReject "int a[3]; int *p = &a[5]; int main(void) { return 0; }"
#guard bothReject "int a[3]; int *p = a - 1; int main(void) { return 0; }"
#guard bothReject "int a[3]; int *ps[2] = { a, a + 7 }; int main(void) { return 0; }"
#guard bothReject "int a[3]; int *p = 1 ? a + 9 : a; int main(void) { return 0; }"
-- §6.3.2.3p7: a conversion to a pointer to a type it is not aligned for
#guard bothReject "int a[3]; int *p = (int *)((char *)a + 1); int main(void) { return 0; }"
-- the address constants whose values are defined, one past the end included
#guard lunitOf "int a[3]; int *p = a + 3; int *q = &a[1] - 1; int *r = (int *)((char *)a + 4);
  int *s = 0 ? a + 9 : a; struct T { char c; int x; } t; int *u = &t.x;
  int main(void) { return 0; }" == some ["main"]
#guard elabOk "int a[3]; int *p = a + 3; int *q = &a[1] - 1; int *r = (int *)((char *)a + 4);
  int *s = 0 ? a + 9 : a; struct T { char c; int x; } t; int *u = &t.x;
  int main(void) { return 0; }"
-- §5.1.2.2.1p1: `main` returns `int`, with no parameters or with two
#guard bothReject "void main(void) { }"
#guard bothReject "long main(void) { return 0; }"
#guard bothReject "int main(int a) { return 0; }"
#guard lunitOf "int main(int argc, char *argv[]) { return argc; }" == some ["main"]
-- §6.2.1p4, §6.7p3: a parameter is not declared again in the outermost
-- block of the body, but may be in a block in it
#guard bothReject "int f(int a) { int a = 1; return a; } int main(void) { return f(0); }"
#guard bothReject "int f(int a) { enum { a }; return 0; } int main(void) { return f(0); }"
#guard lunitOf "int f(int a) { { int a = 1; return a; } } int main(void) { return f(0); }" ==
  some ["f", "main"]
-- §6.7p3: no identifier is declared twice without linkage in one block
#guard bothReject "int main(void) { int x; int x; return 0; }"
#guard bothReject "int main(void) { int x; long x; return 0; }"
#guard bothReject "int main(void) { int x = 1; { int y; int y; } return x; }"
#guard bothReject "int main(void) { typedef int T; int T; return 0; }"
#guard bothReject "int main(void) { enum { A }; int A; return 0; }"
#guard lunitOf "int main(void) { int x = 1; { int x = 2; } for (int x = 0; x < 1; x++) { int x = 3; } return x; }" ==
  some ["main"]
-- `static` first in a function definition: internal linkage (§6.2.2p3),
-- which in a program of one translation unit denotes the same function
-- as external linkage would (`lnoStatic`)
#guard lunitOf "static int f(int x) { return x + 1; } int main(void) { return f(1); }" == some ["f", "main"]
#guard coreRun "static int f(int x) { return x + 1; } int main(void) { return f(1); }" == some 2
#guard lunitOf "static void g(int *p) { *p = 3; } int main(void) { int x; g(&x); return x; }" == some ["g", "main"]
#guard coreRun "static void g(int *p) { *p = 3; } int main(void) { int x; g(&x); return x; }" == some 3
#guard lunitOf "static long *id(long *p) { return p; } int main(void) { long x = 4; return (int)*id(&x); }" == some ["id", "main"]
#guard coreRun "static long *id(long *p) { return p; } int main(void) { long x = 4; return (int)*id(&x); }" == some 4
-- and in a declaration that is no definition (`lprotoOf`)
#guard lunitOf "static int odd(int n); static int even(int n) { return n == 0 ? 1 : odd(n - 1); } static int odd(int n) { return n == 0 ? 0 : even(n - 1); } int main(void) { return even(4); }" ==
  some ["even", "odd", "main"]
#guard coreRun "static int odd(int n); static int even(int n) { return n == 0 ? 1 : odd(n - 1); } static int odd(int n) { return n == 0 ? 0 : even(n - 1); } int main(void) { return even(4); }" == some 1
-- `static` elsewhere among the specifiers is not of the fragment
#guard lunitOf "int static f(void) { return 1; } int main(void) { return f(); }" == none
-- a declaration with external linkage and then a definition with
-- `static` is undefined (§6.2.2p7): the surface semantics reads it, and
-- the implementation rejects it, so no program has it
#guard lunitOf "int f(int); static int f(int x) { return x; } int main(void) { return f(1); }" == some ["f", "main"]
#guard coreRun "int f(int); static int f(int x) { return x; } int main(void) { return f(1); }" == none
-- `main` with internal linkage is no entry point (§5.1.2.2.1)
#guard coreRun "static int main(void) { return 0; }" == none

-- `static` first in a declaration of an object at file scope: internal
-- linkage (§6.2.2p3), the same object as with external linkage in a
-- program of one translation unit (`lfileDecl`)
#guard lobjsOf "static int n = 3; int main(void) { return n; }" == some [("n", true)]
#guard coreRun "static int n = 3; int main(void) { return n; }" == some 3
#guard lobjsOf "static int n; int main(void) { n = 5; return n; }" == some [("n", false)]
#guard coreRun "static int n; int main(void) { n = 5; return n; }" == some 5
#guard lobjsOf "static int a[] = { 1, 2, 3 }; int main(void) { return a[2]; }" == some [("a", true)]
#guard coreRun "static int a[] = { 1, 2, 3 }; int main(void) { return a[2]; }" == some 3
#guard lobjsOf "static const long k = 7; static int f(void) { return (int)k; } int main(void) { return f(); }" == some [("k", true)]
#guard coreRun "static const long k = 7; static int f(void) { return (int)k; } int main(void) { return f(); }" == some 7
#guard lobjsOf "static int n; static int n = 4; extern int n; int main(void) { return n; }" == some [("n", true)]
#guard coreRun "static int n; static int n = 4; extern int n; int main(void) { return n; }" == some 4
-- a tentative definition with internal linkage is not of an incomplete
-- type (§6.9.2p3)
#guard lobjsOf "static int a[]; int main(void) { return 0; }" == none
-- a declaration with external and then one with internal linkage is
-- undefined (§6.2.2p7): the implementation rejects it
#guard coreRun "int n; static int n; int main(void) { return n; }" == none
#guard coreRun "extern int n; static int n; int main(void) { return n; }" == none

-- the constraints `lunitOk` checks hold of `static` objects and
-- functions as of the others: the initializer of an object with static
-- storage duration is a constant expression (§6.7.9p4), an address
-- constant may be one of an object with internal linkage (§6.6p9), and
-- a body's labels and scopes are checked (§6.8.6.1p1, §6.7p3)
#guard lobjsOf "static int n = 1; static int m = n; int main(void) { return m; }" == none
#guard lobjsOf "static int a[2]; static int *p = &a[1]; int main(void) { return *p; }" ==
  some [("a", false), ("p", true)]
#guard coreRun "static int a[2]; static int *p = &a[1]; int main(void) { *p = 4; return a[1]; }" == some 4
#guard lunitOf "static int f(void) { goto out; return 1; } int main(void) { return f(); }" == none
#guard lunitOf "static int f(void) { int x; int x; return 0; } int main(void) { return f(); }" == none

-- members of a real floating type in the types of file scope
-- (§6.7.2.1p3, §6.2.5p10, `memTy`): the type has its layout (the
-- psABI's sizes and alignments), and objects of it may exist, but no
-- expression of the fragment designates such a member (`pty`)
#guard lunitOf "typedef struct { long long a; long double b; } T; int main(void) { return (int)sizeof(T); }" ==
  some ["main"]
#guard coreRun "typedef struct { long long a; long double b; } T; int main(void) { return (int)sizeof(T); }" ==
  some 32
#guard lunitOf "typedef struct { long long a; long double b; } T; int main(void) { return (int)_Alignof(T); }" ==
  some ["main"]
#guard coreRun "typedef struct { long long a; long double b; } T; int main(void) { return (int)_Alignof(T); }" ==
  some 16
#guard lunitOf "#include <stddef.h>\nint main(void) { return (int)_Alignof(max_align_t); }" == some ["main"]
#guard coreRun "#include <stddef.h>\nint main(void) { return (int)_Alignof(max_align_t); }" == some 16
#guard lunitOf "#include <stddef.h>\nint main(void) { int a[3] = { 1, 2, 3 }; return (int)(&a[2] - &a[0]); }" ==
  some ["main"]
#guard lunitOf "struct S { float f[3]; int x; }; int main(void) { return (int)sizeof(struct S); }" == some ["main"]
#guard coreRun "struct S { float f[3]; int x; }; int main(void) { return (int)sizeof(struct S); }" == some 16
#guard lunitOf "union U { double d; char c; }; int main(void) { return (int)sizeof(union U); }" == some ["main"]
#guard coreRun "union U { double d; char c; }; int main(void) { return (int)sizeof(union U); }" == some 8
#guard lunitOf "struct S { int x; double d; }; int main(void) { struct S s; s.x = 3; return s.x; }" == some ["main"]
#guard coreRun "struct S { int x; double d; }; int main(void) { struct S s; s.x = 3; return s.x; }" == some 3
#guard lobjsOf "struct S { int x; double d; } g; int main(void) { g.x = 2; return g.x; }" == some [("g", false)]
#guard coreRun "struct S { int x; double d; } g; int main(void) { g.x = 2; return g.x; }" == some 2
-- an integer is converted to the type of a floating member (§6.3.1.4p2)
#guard lunitOf "struct S { int x; double d; }; int main(void) { struct S s; s.d = 1; return 0; }" == some ["main"]
#guard lunitOf "struct S { int x; double d; }; int main(void) { struct S s; s.x = (int)sizeof(s.d); return s.x; }" ==
  some ["main"]
#guard lunitOf "struct S { int x; double d; }; int main(void) { struct S s; double *p = &s.d; return 0; }" == some ["main"]
-- a pointer to a floating type, a floating object and a floating member of a
-- type in a block
#guard lunitOf "struct S { double *p; }; int main(void) { return 0; }" == some ["main"]
#guard lunitOf "double d; int main(void) { return 0; }" == some ["main"]
#guard lunitOf "int main(void) { struct S { int x; double d; } s; s.x = 1; return s.x; }" == some ["main"]
-- the same with `long double`
#guard lunitOf "long double d; int main(void) { return 0; }" != none
#guard lunitOf "int main(void) { struct S { int x; long double d; } s; s.x = 1; return s.x; }" != none
#guard coreRun "int main(void) { struct S { int x; double d; } s; s.x = 1; return s.x; }" == some 1

/-! ## Members that point to structures not complete yet (§6.7.2.1p3, §6.2.5p20) -/

-- a structure with a member that points to the structure itself
-- (§6.7.2.3p9): its type is complete at the end of the member list
-- (§6.7.2.1p8), where the member is used
#guard lunitOf "struct node { int v; struct node *next; };
  int main(void) { struct node b = {2, 0}; struct node a = {1, &b}; return a.next->v + a.v; }" ==
  some ["main"]
#guard coreRun "struct node { int v; struct node *next; };
  int main(void) { struct node b = {2, 0}; struct node a = {1, &b}; return a.next->v + a.v; }" ==
  some 3
#guard lunitOf "struct tree { int v; struct tree *l, *r; };
  static int sum(struct tree *t) { if (!t) return 0; return t->v + sum(t->l) + sum(t->r); }
  int main(void) { struct tree x = {1, 0, 0}, y = {2, 0, 0}, z = {3, &x, &y};
    return sum(&z); }" == some ["sum", "main"]
#guard coreRun "struct tree { int v; struct tree *l, *r; };
  static int sum(struct tree *t) { if (!t) return 0; return t->v + sum(t->l) + sum(t->r); }
  int main(void) { struct tree x = {1, 0, 0}, y = {2, 0, 0}, z = {3, &x, &y};
    return sum(&z); }" == some 6
-- in a block, and an array of such pointers
#guard lunitOf "int main(void) { struct n { struct n *kid[2]; int v; } a, b;
  b.v = 4; a.kid[1] = &b; a.kid[0] = 0; return a.kid[1]->v; }" == some ["main"]
#guard coreRun "int main(void) { struct n { struct n *kid[2]; int v; } a, b;
  b.v = 4; a.kid[1] = &b; a.kid[0] = 0; return a.kid[1]->v; }" == some 4
-- the pointer is moved by an integer where its type is complete
#guard coreRun "struct node { int v; struct node *next; };
  int main(void) { struct node a[2] = {{1, 0}, {5, 0}}; a[0].next = a; return (a[0].next + 1)->v; }" ==
  some 5
#guard lunitOf "struct node { int v; struct node *next; };
  int main(void) { struct node a[2] = {{1, 0}, {5, 0}}; a[0].next = a; return (a[0].next + 1)->v; }" ==
  some ["main"]
-- still outside: a member of the incomplete type itself (§6.7.2.1p3)
#guard lunitOf "struct s { int v; struct s inner; }; int main(void) { return 0; }" == none
#guard lunitOf "struct s { int v; struct s *volatile p; }; int main(void) { return 0; }" == some ["main"]

/-! ## `__counted_by` on pointer parameters (safecc's, not C's) -/

-- the qualifier promises the safe profile that the parameter points to
-- the first of `n` elements; in C17 it means nothing (`<safecc.h>` makes
-- it nothing for other compilers), and the parameter is a plain pointer
#guard lunitOf "#include <safecc.h>
  static int sum(const int *__counted_by(n) a, int n) { int s = 0; for (int i = 0; i < n; i++) s += a[i]; return s; }
  int main(void) { int a[3] = {1, 2, 3}; return sum(a, 3); }" == some ["sum", "main"]
#guard coreRun "#include <safecc.h>
  static int sum(const int *__counted_by(n) a, int n) { int s = 0; for (int i = 0; i < n; i++) s += a[i]; return s; }
  int main(void) { int a[3] = {1, 2, 3}; return sum(a, 3); }" == some 6
-- the count after the pointer, of a narrow type, and the pointer written through
#guard lunitOf "#include <safecc.h>
  static void fill(long *__counted_by(n) p, unsigned char n) { for (unsigned char i = 0; i < n; i++) p[i] = i; }
  int main(void) { long a[4]; fill(a, 4); return (int)(a[1] + a[3]); }" == some ["fill", "main"]
#guard coreRun "#include <safecc.h>
  static void fill(long *__counted_by(n) p, unsigned char n) { for (unsigned char i = 0; i < n; i++) p[i] = i; }
  int main(void) { long a[4]; fill(a, 4); return (int)(a[1] + a[3]); }" == some 4
-- the plain C meaning: a subscript past the count but inside the array is
-- defined, as it is without the qualifier (the unchecked compilation
-- does not check the count)
#guard lunitOf "#include <safecc.h>
  static int at(const int *__counted_by(n) p, int n, int i) { return p[i] + n; }
  int main(void) { int a[3] = {1, 2, 3}; return at(a, 1, 2); }" == some ["at", "main"]
#guard coreRun "#include <safecc.h>
  static int at(const int *__counted_by(n) p, int n, int i) { return p[i] + n; }
  int main(void) { int a[3] = {1, 2, 3}; return at(a, 1, 2); }" == some 4
-- the qualifier on another pointer than the parameter's is outside
#guard lunitOf "#include <safecc.h>
  static int f(int *__counted_by(n) *p, int n) { return n; }
  int main(void) { return 0; }" == none

/-! ## Structures and unions passed and returned by value (§6.5.2.2p4, §6.8.6.4p3) -/

-- a structure returned and passed by value: its bytes are copied
#guard lunitOf "struct P { int x, y; };
  static struct P mk(int x, int y) { struct P p; p.x = x; p.y = y; return p; }
  static int sum(struct P p) { return p.x + p.y; }
  int main(void) { struct P a; a = mk(3, 4); return sum(a); }" == some ["mk", "sum", "main"]
#guard coreRun "struct P { int x, y; };
  static struct P mk(int x, int y) { struct P p; p.x = x; p.y = y; return p; }
  static int sum(struct P p) { return p.x + p.y; }
  int main(void) { struct P a; a = mk(3, 4); return sum(a); }" == some 7
-- the parameter is a copy: what the function stores in it is not the
-- caller's (§6.5.2.2p4, §6.9.1p10)
#guard lunitOf "struct P { int x, y; };
  static int bump(struct P p) { p.x = 10; return p.x; }
  int main(void) { struct P a; a.x = 1; a.y = 2; int r = bump(a); return r + a.x; }" == some ["bump", "main"]
#guard coreRun "struct P { int x, y; };
  static int bump(struct P p) { p.x = 10; return p.x; }
  int main(void) { struct P a; a.x = 1; a.y = 2; int r = bump(a); return r + a.x; }" == some 11
-- a union, and a structure returned from a call passed on to another
#guard lunitOf "union U { int i; char c; };
  static union U id(union U u) { return u; }
  int main(void) { union U u; u.i = 5; union U v; v = id(id(u)); return v.i; }" == some ["id", "main"]
#guard coreRun "union U { int i; char c; };
  static union U id(union U u) { return u; }
  int main(void) { union U u; u.i = 5; union U v; v = id(id(u)); return v.i; }" == some 5
-- a call whose structure is discarded
#guard lunitOf "struct P { int x, y; };
  static int n;
  static struct P f(void) { struct P p; n++; p.x = n; p.y = 0; return p; }
  int main(void) { f(); f(); return n; }" == some ["f", "main"]
#guard coreRun "struct P { int x, y; };
  static int n;
  static struct P f(void) { struct P p; n++; p.x = n; p.y = 0; return p; }
  int main(void) { f(); f(); return n; }" == some 2
-- a member of the value of a call, which the implementation keeps in an
-- object (§6.5.2.3p3, §6.2.4p8)
#guard lunitOf "struct P { int x, y; };
  static struct P mk(void) { struct P p; p.x = 1; p.y = 2; return p; }
  int main(void) { return mk().y; }" == some ["mk", "main"]
#guard coreRun "struct P { int x, y; };
  static struct P mk(void) { struct P p; p.x = 1; p.y = 2; return p; }
  int main(void) { return mk().y; }" == some 2

/-! ## String literals (§6.4.5p6, p7) -/

-- a character string literal designates an array of its characters and a
-- null character, with static storage duration, which the unit declares
-- before its own declarations, one for each distinct literal (§6.4.5p7
-- leaves it unspecified whether identical literals share one)
#guard lobjsOf "static int len(const char *s) { int n = 0; while (s[n]) n++; return n; }
  int main(void) { return len(\"hello\") + len(\"ab\") + len(\"hello\"); }" ==
  some [(".lit.104.101.108.108.111", true), (".lit.97.98", true)]
#guard coreRun "static int len(const char *s) { int n = 0; while (s[n]) n++; return n; }
  int main(void) { return len(\"hello\") + len(\"ab\") + len(\"hello\"); }" == some 12
-- the array is `const`, the literal is not: it converts to `char *`
-- (§6.4.5p6), and `sizeof` gives the size of the array (§6.5.3.4p2)
#guard lunitOf "int main(void) { char *p = \"xyz\"; return p[1] + (int)sizeof \"xyz\"; }" ==
  some ["main"]
#guard coreRun "int main(void) { char *p = \"xyz\"; return p[1] + (int)sizeof \"xyz\"; }" == some 125
#guard (lunitIn (fun _ => default) "int main(void) { return \"a\"[0]; }").map
  (·.2.map fun o => (o.name, o.const)) == some [(".lit.97", true)]
-- the empty literal is an array of one null character
#guard lunitOf "int main(void) { return \"\"[0]; }" == some ["main"]
#guard coreRun "int main(void) { return \"\"[0]; }" == some 0
-- a literal in an initializer of a pointer, in a condition, and an array
-- initialized by a literal, which copies it (§6.7.9p14)
#guard lunitOf "int main(void) { const char *t = \"ab\"; char s[] = \"ab\"; s[0] = 'c';
  if (\"q\"[0] == 'q') return s[0] - t[0]; return 9; }" == some ["main"]
#guard coreRun "int main(void) { const char *t = \"ab\"; char s[] = \"ab\"; s[0] = 'c';
  if (\"q\"[0] == 'q') return s[0] - t[0]; return 9; }" == some 2
-- modifying the array is undefined (§6.4.5p7): the program is of the
-- fragment, and the store fails, the array being in read-only storage
#guard lunitOf "int main(void) { char *p = \"ab\"; p[0] = 'x'; return 0; }" == some ["main"]
#guard coreRun "int main(void) { char *p = \"ab\"; p[0] = 'x'; return 0; }" == none
-- a literal in the initializer of an object with static storage
-- duration: the address of its array is an address constant (§6.6p9)
#guard lunitOf "const char *g = \"ab\"; int main(void) { return g[1]; }" == some ["main"]
#guard coreRun "const char *g = \"ab\"; int main(void) { return g[1]; }" == some 98
#guard lunitOf "const char *names[3] = {\"ab\", \"c\", \"ab\"};
  int main(void) { return names[1][0] + (names[0] == names[2]); }" == some ["main"]
#guard coreRun "const char *names[3] = {\"ab\", \"c\", \"ab\"};
  int main(void) { return names[1][0] + (names[0] == names[2]); }" == some 100
#guard lunitOf "const char *g = \"abc\" + 1; int main(void) { return *g; }" == some ["main"]
#guard coreRun "const char *g = \"abc\" + 1; int main(void) { return *g; }" == some 98
-- string literals with a prefix: the element type is part of the name of the array, as one with the same
-- characters and another prefix has other elements (§6.4.5p6)
#guard coreRun "int main(void) { return L\"ab\"[0]; }" == some 97
#guard lunitOf "int main(void) { return L\"ab\"[0]; }" == some ["main"]
#guard coreRun "const int *g = L\"abc\" + 1; const char *h = \"abc\"; int main(void) { return *g + (u\"abc\"[2] - h[2]) + sizeof U\"abc\"; }" == some 114


/-! ## Objects of blocks with static storage duration (§6.2.4p3, §6.7.1) -/

-- objects of the program, under names no identifier has (`Elab.statName`);
-- initialized once, before the program starts (§5.1.2p1, §6.7.9p10), not
-- where the block declares them (`lstatItem`)
#guard lunitOf "int f(void) { static int calls; calls++; return calls; }
  int main(void) { f(); f(); return f(); }" == some ["f", "main"]
#guard coreRun "int f(void) { static int calls; calls++; return calls; }
  int main(void) { f(); f(); return f(); }" == some 3
#guard lunitOf "int f(void) { static int n = 5; return n++; } int main(void) { f(); return f(); }" ==
  some ["f", "main"]
#guard coreRun "int f(void) { static int n = 5; return n++; } int main(void) { f(); return f(); }" ==
  some 6
-- in the order of the declarations of the unit (`InitMem`)
#guard lobjsOf "int a; int f(void) { static int s = 2; return s; } int b; int main(void) { return f(); }" ==
  some [("a", false), ("s.0", true), ("b", false)]
-- a `const` table is in read-only storage (§6.7.3p6, `lprotect`)
#guard (lunitIn (fun _ => default) "int days(int m) {
    static const int d[12] = {31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31}; return d[m]; }
  int main(void) { return days(1); }").map (·.2.map fun o => (o.name, o.const)) ==
  some [("d.0", true)]
#guard coreRun "int days(int m) {
    static const int d[12] = {31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31}; return d[m]; }
  int main(void) { return days(1); }" == some 28
-- the same identifier in two functions, and in a nested block, where it
-- hides an identifier of file scope only in its scope (§6.2.1p4)
#guard lunitOf "int x = 7; int f(void) { static int c; return ++c; }
  int g(void) { int y = x; { static int x = 1; y += x++; } return y + x; }
  int main(void) { static int c = 10; return f() + g() + g() + c; }" == some ["f", "g", "main"]
#guard coreRun "int x = 7; int f(void) { static int c; return ++c; }
  int g(void) { int y = x; { static int x = 1; y += x++; } return y + x; }
  int main(void) { static int c = 10; return f() + g() + g() + c; }" == some 42
-- a table of strings, and a pointer to an object of file scope
#guard lunitOf "int k = 3; int f(int i) { static const char *names[2] = {\"ab\", \"c\"};
  static int *p = &k; return names[i][0] + *p; } int main(void) { return f(1); }" == some ["f", "main"]
#guard coreRun "int k = 3; int f(int i) { static const char *names[2] = {\"ab\", \"c\"};
  static int *p = &k; return names[i][0] + *p; } int main(void) { return f(1); }" == some 102
-- the size of a parameter (§6.6p6), and a type of the block
#guard lunitOf "int f(int n) { static int s = sizeof(n); return s; } int main(void) { return f(1); }" ==
  some ["f", "main"]
#guard coreRun "int f(int n) { static int s = sizeof(n); return s; } int main(void) { return f(1); }" ==
  some 4
#guard lunitOf "int main(void) { struct P { int a; }; static struct P p; return p.a; }" == some ["main"]
#guard coreRun "int main(void) { struct P { int a; }; static struct P p; return p.a; }" == some 0
-- a compound literal, of automatic storage duration in a block (§6.5.2.5p5):
-- the elaborator still rejects the initializer (§6.7.9p4)
#guard lunitOf "int main(void) { static int *p = (int[]){1}; return *p; }" == none
#guard coreRun "int main(void) { static int *p = (int[]){1}; return *p; }" == none
-- with a structure returned by value and a string literal
#guard lunitOf "struct P { int x, y; };
  static struct P next(void) { static struct P last = {1, 2}; last.x += last.y; return last; }
  static int len(const char *s) { int n = 0; while (s[n]) n++; return n; }
  int main(void) { struct P p = next(); p = next(); return p.x + len(\"abc\"); }" ==
  some ["next", "len", "main"]
#guard coreRun "struct P { int x, y; };
  static struct P next(void) { static struct P last = {1, 2}; last.x += last.y; return last; }
  static int len(const char *s) { int n = 0; while (s[n]) n++; return n; }
  int main(void) { struct P p = next(); p = next(); return p.x + len(\"abc\"); }" == some 8
#guard lunitOf "int main(void) { static int a = 1; { static int a = 2; return a; } }" ==
  some ["main"]
#guard coreRun "int main(void) { static int a = 1; { static int a = 2; return a; } }" == some 2

-- the values of the next programs are those clang's executables return
-- a counter that keeps its value between calls (§6.2.4p3)
def statCounter : String := "int next(void) { static int n = 10; static unsigned char calls; calls += 200; n += 3; return n * 1000 + calls; }
int main(void) { next(); next(); return next() % 256; }"
#guard lunitOf statCounter == some ["next", "main"]
#guard coreRun statCounter == some 144
-- recursion: every call has the same object (§6.2.4p3)
def statRec : String := "int depth(int n) { static int most; static int now; now++; if (now > most) most = now;
  if (n > 0) depth(n - 1); if (n > 2) depth(n - 3); now--; return most * 10 + now; }
int main(void) { depth(4); return depth(1); }"
#guard lunitOf statRec == some ["depth", "main"]
#guard coreRun statRec == some 50
-- the same identifier in two functions and in nested blocks, hiding a
-- parameter or an object of file scope in its scope only (§6.2.1p4)
def statNames : String := "int x = 7; int f(void) { static int x = 1; return x++; } int g(void) { static int x = 20; { static int x = 40; x++; { int x = 3; x++; } } { static int x = 60; x += 2; return x; } }
int h(int x) { { static int x = 5; x += 5; if (x > 12) return x; } return x; }
int main(void) { f(); f(); g(); int r = f() + g() + x; h(1); r += h(2) + h(3); { extern_: ; static int x; x++; r += x; } return r; }"
#guard lunitOf statNames == some ["f", "g", "h", "main"]
#guard coreRun statNames == some 110
-- initializers in the scope of the declaration (§6.2.1p4): addresses of other
-- objects of the block and of itself, enumeration constants of the block,
-- string literals, arrays of unknown size, no initializer (§6.7.9p10)
def statInits : String := "enum { A = 2, B }; int f(int i) { enum { M = B + 1 }; static int a[M] = {[A] = 7, 8}; static int *const p = &a[A], **pp; static int *q = a + M;
  static const char *const names[] = {\"zero\", \"one\", \"two\"}; static char s[] = \"xyz\"; static int (*fn)(int); pp = (int **)&p; s[i]++;
  static const int len = sizeof names / sizeof names[0], self = (int)sizeof(self); static struct node { int v; struct node *next; } n1 = {1, 0}, n2 = {2, &n1};
  return *p + (int)(q - p) + **pp + names[i][0] + s[i] + len + self + n2.next->v + (fn == 0) + a[3]; }
int main(void) { f(1); return f(1) % 256; }"
#guard lunitOf statInits == some ["f", "main"]
#guard coreRun statInits == some 11
-- structure and union types defined in the declaration, without a tag
-- (§6.7.2.3p6), and typedef names
def statTypes : String := "typedef struct { unsigned lo : 4, hi : 4; } nib; int f(int i) { static const struct { const char *in; int out; } vec[] = {{\"a\", 1}, {\"bc\", 2}, {\"def\", 3}};
  static struct { int n; int hist[4]; } st; static union { int i; char c[4]; } u; typedef int row[2]; static row t[2] = {{1, 2}, {3, 4}};
  st.hist[st.n++ % 4] = vec[i].out; u.i = 0; u.c[0] = (char)i; t[1][0] += st.n;
  return (int)(sizeof vec / sizeof vec[0]) * 10 + st.hist[(st.n - 1) % 4] + vec[i].in[0] - 'a' + u.i + t[1][0]; }
int main(void) { f(0); f(1); return f(2); }"
#guard lunitOf statTypes == some ["f", "main"]
#guard coreRun statTypes == some 47
-- in loops, before a `case` label and after a label that a `goto` jumps to:
-- jumping past the declaration changes nothing (§6.8p3, §5.1.2p1)
def statFlow : String := "int f(int k) { int r = 0; for (int i = 0; i < 3; i++) { static int n = 1; int a = n; n *= 2; r += a; if (i == k) goto out; }
  switch (k) { static int s = 9; case 5: s++; r += s; break; default: r += 100; } return r; out: ; static int z = 3; return r + z++; }
int main(void) { int r = f(1); r += f(5); return (r + f(0)) % 256; }"
#guard lunitOf statFlow == some ["f", "main"]
#guard coreRun statFlow == some 80
-- objects with automatic storage duration as operands of `sizeof` (§6.6p6)
def statSize : String := "int f(int n) { char buf[5]; long l = 1; static int s = sizeof(n) * 10 + sizeof buf + sizeof l; buf[0] = (char)l; return s + buf[0] - 1; }
int main(void) { return f(1); }"
#guard lunitOf statSize == some ["f", "main"]
#guard coreRun statSize == some 53
-- pointers to the objects outlive the calls (§6.2.4p2)
def statPtr : String := "int *cell(int i) { static int c[3] = {1, 2, 3}; return &c[i]; } struct p { int a; struct p *self; };
int main(void) { static struct p me = {4, &me}; *cell(1) += 5; int *q = cell(1); *q *= 2; me.self->self->a++; return *cell(1) * 10 + me.a + *cell(2); }"
#guard lunitOf statPtr == some ["cell", "main"]
#guard coreRun statPtr == some 148
-- `static` after a qualifier (§6.7.2p2, `Ast.orderUnit`)
def statConst : String := "int days(int m) { static const int d[12] = {31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31}; const static int off = 2; return d[m] + off; } int main(void) { return days(1); }"
#guard lunitOf statConst == some ["days", "main"]
#guard coreRun statConst == some 30
-- an initializer that is no constant expression (§6.7.9p4): the value of an
-- object, or the address of one with automatic storage duration (§6.6p9),
-- also where it hides an object of file scope
#guard bothReject "int f(int n) { static int s = n; return s; } int main(void) { return f(1); }"
#guard bothReject "int main(void) { int a = 1; static int *p = &a; return *p; }"
#guard bothReject "int main(void) { int a[2] = {1, 2}; static int *p = a + 1; return *p; }"
#guard bothReject "int main(void) { static int a = 1; static int b = a; return b; }"
#guard bothReject "int y; int main(void) { int y = 1; static int *p = &y; return *p; }"
-- a function declared with `static` in a block (§6.7.1p7)
#guard bothReject "int main(void) { static int f(void); return 0; }"
-- two declarations in one scope (§6.7p3), also of a parameter (§6.2.1p4)
#guard bothReject "int main(void) { static int a; static int a; return a; }"
#guard bothReject "int main(void) { int a = 1; static int a; return a; }"
#guard bothReject "int f(int a) { static int a; return a; } int main(void) { return f(1); }"
-- an incomplete type (§6.7p7)
#guard bothReject "int main(void) { static int a[]; return 0; }"
-- in the declaration of a `for` statement (§6.8.5p3)
#guard bothReject "int main(void) { for (static int i = 0; i < 1; i++) ; return 0; }"
-- a `const` object is not assigned to (§6.5.16p2)
#guard bothReject "int main(void) { static const int a = 1; a = 2; return a; }"
#guard bothReject "int main(void) { static struct S s; return 0; }"
-- not in scope after its block (§6.2.1p4)
#guard bothReject "int main(void) { { static int a = 1; } return a; }"
-- more initializers than elements (§6.7.9p2)
#guard bothReject "int main(void) { static int a[2] = {1, 2, 3}; return a[0]; }"

/-! ## Definitions of structure types with `static` and an object (§6.7.1, §6.2.2p3) -/

-- the object has internal linkage, which in a program of one unit denotes
-- the same object as external linkage would (§6.2.2p2)
#guard lunitOf "static struct { unsigned lo : 4; unsigned hi : 4; int rest; } bits;
  int main(void) { bits.lo = 3; bits.hi = 2; return bits.lo + bits.hi + bits.rest; }" ==
  some ["main"]
#guard coreRun "static struct { unsigned lo : 4; unsigned hi : 4; int rest; } bits;
  int main(void) { bits.lo = 3; bits.hi = 2; return bits.lo + bits.hi + bits.rest; }" == some 5
#guard lobjsOf "static struct P { int a; int b[2]; } p = {4, {5, 6}}; struct P q;
  int main(void) { q.a = 1; return p.b[1] + p.a + q.a; }" == some [("p", true), ("q", false)]
#guard coreRun "static struct P { int a; int b[2]; } p = {4, {5, 6}}; struct P q;
  int main(void) { q.a = 1; return p.b[1] + p.a + q.a; }" == some 11
-- still outside: `static` without a declarator, which declares no object
-- (the elaborator accepts it), and a tentative definition with internal
-- linkage of an incomplete type (§6.9.2p3)
#guard lunitOf "static struct P { int a; }; int main(void) { return 0; }" == none
#guard lunitOf "static struct P { int a; } ps[]; int main(void) { return 0; }" == none

/-! ## Declarations of functions with `static` (§6.7.1, §6.2.2p3) -/

-- mutual recursion through a prototype with internal linkage
#guard lunitOf "static int odd(unsigned n);
  static int even(unsigned n) { if (n == 0) return 1; return odd(n - 1); }
  static int odd(unsigned n) { if (n == 0) return 0; return even(n - 1); }
  int main(void) { return even(10) + odd(7) * 2; }" == some ["even", "odd", "main"]
#guard coreRun "static int odd(unsigned n);
  static int even(unsigned n) { if (n == 0) return 1; return odd(n - 1); }
  static int odd(unsigned n) { if (n == 0) return 0; return even(n - 1); }
  int main(void) { return even(10) + odd(7) * 2; }" == some 3
-- a definition without `static` after it has the internal linkage of the
-- declaration before it (§6.2.2p5, p4); so has a prototype after it
#guard lunitOf "static int f(void); int f(void) { return 4; } int f(void);
  int main(void) { return f(); }" == some ["f", "main"]
#guard coreRun "static int f(void); int f(void) { return 4; } int f(void);
  int main(void) { return f(); }" == some 4
-- still outside: a prototype of a function that the unit uses and does not define,
-- which the fragment asks of each (`lunitA`), and one of another type
-- than the definition (§6.7p4)
#guard lunitOf "static int f(void); int main(void) { return f(); }" == none
#guard lunitOf "static int f(int); int f(void) { return 4; } int main(void) { return f(); }" == none

/-! ## Address constants of arrays in objects with static storage duration (§6.6p9) -/

-- an element of an array member, and the array member itself, converted
-- to a pointer to its first element (§6.3.2.1p3)
#guard lunitOf "struct pair { int a; int b[3]; }; static struct pair v = {1, {2, 3, 4}};
  static int *gr = &v.b[1]; static int *gs = v.b; static int *gq = (&v)->b + 2;
  int main(void) { return *gr * 100 + *gs * 10 + *gq; }" == some ["main"]
#guard coreRun "struct pair { int a; int b[3]; }; static struct pair v = {1, {2, 3, 4}};
  static int *gr = &v.b[1]; static int *gs = v.b; static int *gq = (&v)->b + 2;
  int main(void) { return *gr * 100 + *gs * 10 + *gq; }" == some 324
-- a row of a two-dimensional array
#guard lunitOf "static int m[2][3] = {{1, 2, 3}, {4, 5, 6}}; static int *r = m[1];
  int main(void) { return r[2]; }" == some ["main"]
#guard coreRun "static int m[2][3] = {{1, 2, 3}, {4, 5, 6}}; static int *r = m[1];
  int main(void) { return r[2]; }" == some 6
-- still outside: through the value of an object, which a constant
-- expression does not access (§6.6p9)
#guard lunitOf "struct pair { int a; int b[3]; }; static struct pair v;
  static struct pair *pv = &v; static int *gq = pv->b; int main(void) { return 0; }" == none

/-! ## Function designators (§6.3.2.1p4, §6.5.3.2p3) -/

-- a function designator is converted to a pointer to the function, which
-- is not a null pointer (§6.3.2.3p3); `&f` is that pointer
#guard lunitOf "int g(void) { return 1; } int main(void) { return !g + !&g + (g, 3); }" ==
  some ["g", "main"]
#guard coreRun "int g(void) { return 1; } int main(void) { return !g + !&g + (g, 3); }" == some 3
-- `sizeof` takes no function designator (§6.5.3.4p1), and a pointer to a
-- function is not moved (§6.5.6p2), but compared by `==` (§6.5.9p2)
#guard lunitOf "int g(void) { return 1; } int main(void) { return sizeof g; }" == none
#guard lunitOf "int g(void) { return 1; } int main(void) { return g == g; }" == some ["g", "main"]
#guard lunitOf "int g(void) { return 1; } int main(void) { return !(g + 1); }" == none

/-! ## Parameters of pointer-to-function type (§6.7.6.3p8) -/

-- `int (*f)(int)` declares a parameter of the type pointer to function;
-- the argument `g` is converted to it (§6.5.2.2p7)
#guard lunitOf "int g(int a) { return a; } int h(int (*f)(int), int y) { return y + !f; } int main(void) { return h(g, 2); }" ==
  some ["g", "h", "main"]
#guard coreRun "int g(int a) { return a; } int h(int (*f)(int), int y) { return y + !f; } int main(void) { return h(g, 2); }" ==
  some 2
-- an argument of another function type is not converted (§6.5.16.1p1)
#guard lunitOf "int g(void) { return 1; } int h(int (*f)(int)) { return !f; } int main(void) { return h(g); }" == none

-- a `for` statement whose declaration has several declarators: the block
-- it is equivalent to (§6.8.5.3p1), whose declaration `Ast.splitUnit`
-- splits; the second initializer sees the first identifier (§6.2.1p7)
#guard lunitOf "int main(void) { int r = 0; for (int i = 0, j = i + 5; i < j; i++, j--) r += j - i;
  return r; }" == some ["main"]
#guard coreRun "int main(void) { int r = 0; for (int i = 0, j = i + 5; i < j; i++, j--) r += j - i;
  return r; }" == some 9
#guard lunitOf "int main(void) { int r = 0; for (int i = 0, *p = &r; i < 3; i++) { *p += i; if (i == 1) continue; }
  return r; }" == some ["main"]
#guard coreRun "int main(void) { int r = 0; for (int i = 0, *p = &r; i < 3; i++) { *p += i; if (i == 1) continue; }
  return r; }" == some 3
-- the identifiers are not in scope after the loop (§6.8.5p5)
#guard lunitOf "int main(void) { int i = 7; for (int i = 0, j = 1; i < j; i++) ; return i; }" ==
  some ["main"]
#guard coreRun "int main(void) { int i = 7; for (int i = 0, j = 1; i < j; i++) ; return i; }" == some 7
-- a storage-class specifier other than auto and register: the statement
-- is kept whole, and the elaborator rejects it (§6.8.5p3)
#guard lunitOf "int main(void) { for (static int i = 0, j = 1; i < j; i++) ; return 0; }" == none
#guard coreRun "int main(void) { for (static int i = 0, j = 1; i < j; i++) ; return 0; }" == none
#guard coreRun "int main(void) { for (register int i = 0, j = 1; i < j; i++) ; return 3; }" == some 3

-- static assertions at file scope (§6.7.10): an integer constant
-- expression that does not compare equal to 0; they declare nothing
#guard lunitOf "_Static_assert(sizeof(int) == 4 && sizeof(long) == 8, \"lp64\");
  enum { A = 3 }; _Static_assert(A * 2 == 6 && (unsigned char)-1 == 255, \"A\");
  int main(void) { return A; }" == some ["main"]
#guard coreRun "_Static_assert(sizeof(int) == 4 && sizeof(long) == 8, \"lp64\");
  enum { A = 3 }; _Static_assert(A * 2 == 6 && (unsigned char)-1 == 255, \"A\");
  int main(void) { return A; }" == some 3
#guard lobjsOf "int x = 1; _Static_assert(1, \"one\"); int y; int main(void) { return x + y; }" ==
  some [("x", true), ("y", false)]
-- a static assertion whose value is 0 violates the constraint
-- (§6.7.10p2), and one whose expression is no integer constant
-- expression the syntax (§6.6p6): neither is of the fragment, and the
-- elaborator rejects both
#guard lunitOf "_Static_assert(1 + 1 == 3, \"no\"); int main(void) { return 0; }" == none
#guard coreRun "_Static_assert(1 + 1 == 3, \"no\"); int main(void) { return 0; }" == none
#guard lunitOf "enum { A = 3 }; _Static_assert(A - 3, \"no\"); int main(void) { return 0; }" == none
#guard lunitOf "int x = 1; _Static_assert(x, \"x\"); int main(void) { return 0; }" == none
#guard coreRun "int x = 1; _Static_assert(x, \"x\"); int main(void) { return 0; }" == none

/-! ## Calls through pointers to functions (§6.5.2.2p1, p9) -/

-- a parameter of a pointer-to-function type is called (§6.5.2.2p1), passed
-- on and assigned; a call of a function returning `void` through it is a
-- void expression (§6.5.2.2p5, §6.3.2.2p1)
def fnPtrCalls : String := "static int twice(int x) { return 2 * x; }
static int inc(int x) { return x + 1; }
static int apply(int (*f)(int), int x) { return f(x); }
static int fold(int (*f)(int), int n, int acc) {
  return n > 0 ? fold(f, n - 1, apply(f, acc)) : acc;
}
static void set(int *p, int v) { *p = v; }
static int store(void (*put)(int *, int), int v) {
  int x = 0;
  put(&x, v);
  (void)put(&x, x + 1), x++;
  return x;
}
static int pick(int (*f)(int), int y) { if (y > 3) f = inc; return f(y); }
int main(void) {
  int r = apply(twice, 5) + apply(&inc, 1);
  r += fold(twice, 4, 1);
  r += store(set, 7);
  return r + pick(twice, 5) + pick(twice, 1);
}"
#guard lunitOf fnPtrCalls == some ["twice", "inc", "apply", "fold", "set", "store", "pick", "main"]
#guard coreRun fnPtrCalls == some 45
-- the pointer is read unsequenced with the arguments (§6.5.2.2p10)
#guard lunitOf "int g(int a) { return a + 1; } int h(int (*f)(int), int y) { return f(f(y)) + (f(y), 1); } int main(void) { return h(g, 2); }" ==
  some ["g", "h", "main"]
#guard coreRun "int g(int a) { return a + 1; } int h(int (*f)(int), int y) { return f(f(y)) + (f(y), 1); } int main(void) { return h(g, 2); }" ==
  some 5
-- arguments that cannot be passed to the parameters (§6.5.2.2p2)
#guard lunitOf "int g(int a) { return a; } int h(int (*f)(int)) { return f(1, 2); } int main(void) { return h(g); }" == none
-- a pointer converted to another function type, through which a call
-- is undefined (§6.5.2.2p9): the unit is of the fragment, and its program has no value
#guard (lunitOf "int g(long a) { return a; } int h(int (*f)(int)) { return f(1); } int main(void) { return h((int (*)(int))g); }").isSome
#guard coreRun "int g(long a) { return a; } int h(int (*f)(int)) { return f(1); } int main(void) { return h((int (*)(int))g); }" == none

/-! ## Calls through `*f` (§6.5.3.2p4, §6.3.2.1p4) -/

-- `*f` is a function designator, converted to the pointer `f` again, so
-- `(*f)(x)` and `(**f)(x)` are the call `f(x)`; so is `(*g)(x)` for a
-- function `g`, and a call through any other expression whose value is a
-- pointer to a function (§6.5.2.2p1)
#guard lunitOf "int g(int a) { return a + 1; } int h(int (*f)(int), int y) { return (*f)(y) * 100 + (**f)((*f)(y)); }
  int main(void) { return h(g, 2); }" == some ["g", "h", "main"]
#guard coreRun "int g(int a) { return a + 1; } int h(int (*f)(int), int y) { return (*f)(y) * 100 + (**f)((*f)(y)); }
  int main(void) { return h(g, 2); }" == some 304
#guard lunitOf "int g(int a) { return a + 1; } int main(void) { return (*g)(1) + (g)(2) + (&g)(3) + (***g)(4); }" ==
  some ["g", "main"]
#guard coreRun "int g(int a) { return a + 1; } int main(void) { return (*g)(1) + (g)(2) + (&g)(3) + (***g)(4); }" ==
  some 14
-- a callee that is an assignment or a comma expression
#guard lunitOf "int g(int a) { return a + 1; } int h(int (*f)(int), int (*e)(int)) { return (f = e)(7) + (1, *f)(8); }
  int main(void) { return h(g, g); }" == some ["g", "h", "main"]
#guard coreRun "int g(int a) { return a + 1; } int h(int (*f)(int), int (*e)(int)) { return (f = e)(7) + (1, *f)(8); }
  int main(void) { return h(g, g); }" == some 17
-- a function that returns `void`, called through `*f` as a void expression
#guard lunitOf "void set(int *p, int v) { *p = v; } int h(void (*f)(int *, int)) { int x; (*f)(&x, 5);
  (void)(**f)(&x, x + 1); return (*f)(&x, x + 1), x; } int main(void) { return h(set); }" ==
  some ["set", "h", "main"]
#guard coreRun "void set(int *p, int v) { *p = v; } int h(void (*f)(int *, int)) { int x; (*f)(&x, 5);
  (void)(**f)(&x, x + 1); return (*f)(&x, x + 1), x; } int main(void) { return h(set); }" == some 7
-- `*f` of a null pointer is undefined (§6.5.3.2p4), and so is the call
#guard coreRun "int h(int (*f)(int)) { return (*f)(1); } int main(void) { return h(0); }" == none
example (m : Mem) : derefFn m (.ptr .null) = .error .notAFunction := rfl
-- `sizeof` takes no function designator (§6.5.3.4p1); a value that is no
-- pointer to a function is not called (§6.5.2.2p1); nor may a value of
-- type `void` be used (§6.3.2.2p1)
#guard bothReject "int h(int (*f)(int)) { return sizeof *f; } int main(void) { return 0; }"
#guard bothReject "int h(int *f) { return (*f)(1); } int main(void) { return 0; }"
#guard bothReject "int h(void (*f)(int)) { return (*f)(1); } int main(void) { return 0; }"
#guard bothReject "int h(int (*f)(int)) { return (*f)(1, 2); } int main(void) { return 0; }"
-- `*f` is no lvalue (§6.5.16p2)
#guard bothReject "int h(int (*f)(int)) { *f = f; return 0; } int main(void) { return 0; }"

/-! ## Objects and typedef names of pointer-to-function type (§6.7.6.1, §6.7.8) -/

-- a typedef name of a pointer-to-function type, as the type of a
-- parameter, of a definition and of a declaration, of an object, of the
-- elements of an array and of the result of a function (§6.7.8p3)
def fnPtrTypedefs : String := "typedef int (*op)(int, int); typedef void (*const act)(int *);
static int add(int a, int b) { return a + b; } static int sub(int a, int b) { return a - b; }
static void inc(int *p) { ++*p; }
static int apply(op f, int a, int b); static op pick(int w) { return w ? add : sub; }
static int apply(op f, int a, int b) { return f(a, b); }
int main(void) { op f = add; act g = inc; op t[2] = {sub, add}; int r = apply(f, 3, 4); f = pick(0);
  g(&r); { typedef int (*op)(int, int); op h = f; r = r * 10 + h(9, 4); }
  return r * 2 + t[1](1, 1) + (*t)(5, 4) + pick(1)(2, 2) + (r = f(1, 1), r); }"
#guard lunitOf fnPtrTypedefs == some ["add", "sub", "inc", "pick", "apply", "main"]
#guard coreRun fnPtrTypedefs == some 177
-- `?:` with two pointers to functions of the same type (§6.5.15p3), and of
-- different types
#guard lunitOf "int f(void) { return 1; } int g(void) { return 2; } int main(void) { return (f ? g : f)() * 10 + (0 ? &g : *f)(); }" ==
  some ["f", "g", "main"]
#guard coreRun "int f(void) { return 1; } int g(void) { return 2; } int main(void) { return (f ? g : f)() * 10 + (0 ? &g : *f)(); }" ==
  some 21
#guard bothReject "int f(void) { return 1; } int g(int a) { return a; } int main(void) { return !(1 ? f : g); }"
-- objects declared as pointers to functions, arrays of them and pointers
-- to such pointers (§6.7.6.1, §6.7.6.2, §6.7.6.3), in blocks and at file
-- scope, where they are null pointers at first (§6.7.9p10)
def fnPtrObjects : String := "int add(int a, int b) { return a + b; } int one(void) { return 1; }
void set(int *p) { *p = 5; }
int (*gf)(int, int); static int (*gt[2])(void); int (**gp)(int, int) = &gf;
int main(void) { int (*f)(int, int) = add; int (*const k)(void) = one; void (*s)(int *); int x;
  int (*t[3])(int, int) = {add, f}; int (**pp)(int, int) = t + 1;
  s = set; s(&x); gf = f; gt[1] = one; if (gt[0] || t[2]) return 0;
  for (int (*q)(void) = k; x < 7; x += q()) ;
  return f(x, 1) + (*pp)(2, 2) + (**gp)(3, 3) + gt[1]() + (*k)(); }"
#guard lunitOf fnPtrObjects == some ["add", "one", "set", "main"]
#guard coreRun fnPtrObjects == some 20
-- a call through an object that holds a null pointer is undefined
-- (§6.5.2.2p1), and so is one through an object that is not initialized
#guard lunitOf "int (*g)(void); int main(void) { return g(); }" == some ["main"]
#guard coreRun "int (*g)(void); int main(void) { return g(); }" == none
#guard coreRun "int main(void) { int (*g)(void); return g(); }" == none
-- a `const` pointer to a function is not modified (§6.5.16p2), and the
-- function is of the type the pointer points to (§6.5.16.1p1)
#guard bothReject "int f(void) { return 1; } int main(void) { int (*const g)(void) = f; g = f; return 0; }"
#guard bothReject "int f(void) { return 1; } int main(void) { int (*g)(int) = f; return 0; }"
#guard bothReject "typedef int (*op)(int); int f(void) { return 1; } int main(void) { op g; g = f; return 0; }"
-- with `, ...` (§6.7.6.3p9)
#guard (lunitOf "int main(void) { int (*g)(int, ...) = 0; return !g; }").isSome

/-! ## Typedef names of function types (§6.7.8p3) -/

-- a function type a typedef name names: declarations of functions with it,
-- `static` or not, pointers to it, and a parameter of it, which is adjusted
-- to a pointer to it (§6.7.6.3p8), in definitions and declarations
def fnTypedefs : String := "typedef int binop(int, int); typedef struct { int a; } pr; typedef void act(pr *);
binop add; static binop sub; act bump;
static int apply(binop f, int a, int b); int twice(binop *, int);
int main(void) { typedef int un(int); pr p = {4}; binop *f = add, *t[2] = {sub, add}; act *g = &bump; un *u = 0;
  g(&p); return apply(sub, 9, 2) * 10 + twice(f, p.a) + t[0](1, 1) + (*t[1])(1, 1) + !u; }
int add(int a, int b) { return a + b; } int sub(int a, int b) { return a - b; }
void bump(pr *p) { p->a++; }
int apply(binop f, int a, int b) { return f(a, b); } int twice(binop *f, int a) { return (*f)(a, a); }"
#guard lunitOf fnTypedefs == some ["main", "add", "sub", "bump", "apply", "twice"]
#guard coreRun fnTypedefs == some 83
-- a function is not defined by a typedef name (§6.9.1p2), does not return a
-- function type (§6.7.6.3p1), and no array has it as its element type
-- (§6.7.6.2p1); nor does an object or a member (§6.7.2.1p3)
#guard bothReject "typedef int f0(void); f0 g { return 1; } int main(void) { return g(); }"
#guard bothReject "typedef int f0(void); f0 g(void); int main(void) { return 0; }"
#guard bothReject "typedef int f0(void); f0 a[2]; int main(void) { return 0; }"
#guard bothReject "typedef int f0(void); struct s { f0 g; }; int main(void) { return 0; }"
#guard bothReject "typedef int f0(void); f0 g = 0; int main(void) { return 0; }"
#guard bothReject "typedef int f0(void); int main(void) { return sizeof(f0); }"
-- the definition has another type (§6.7p4)
#guard bothReject "typedef int f0(void); f0 g; int g(int a) { return a; } int main(void) { return 0; }"
-- a qualified function type is undefined (§6.7.3p9)
#guard lunitOf "typedef int f0(void); int g(void) { return 1; } int main(void) { const f0 *p = 0; return 0; }" == none

/-! ## Members of pointer-to-function type (§6.7.2.1p1) -/

-- members that are pointers to functions, declared so or by a typedef name,
-- arrays of them and `void *`, of structures and unions, also anonymous
-- ones, at file scope and in blocks; calls through them (§6.5.2.2p1), by
-- `.`, `->` and `[]`; a member may point to a function whose parameters
-- point to the structure itself, not complete there (§6.7.6.3p4)
def fnPtrMembers : String := "typedef int bin(int, int);
struct ops { int (*f)(int, int); bin *g[2]; void (*const h)(int *); struct { int (*in)(void); };
  union { bin *u; void *p; }; int n; };
typedef struct node { struct node *next; int (*step)(const struct node *, int); int k; } node;
int add(int a, int b) { return a + b; } int sub(int a, int b) { return a - b; }
void inc(int *p) { ++*p; } int seven(void) { return 7; }
int up(const node *n, int x) { return x + n->k; } int dbl(const node *n, int x) { return x * n->k; }
int run(const node *n, int x) { return n ? run(n->next, n->step(n, x)) : x; }
struct ops mk(void) { struct ops o = {add, {sub, add}, inc}; o.in = seven; o.u = sub; o.n = 1; return o; }
int main(void) { struct ops o = mk(), *p = &o, *t[2] = {p, 0}; int r = o.f(1, 2);
  o.h(&r); p->h(&r); (*p->h)(&r); r += p->g[1](o.g[0](9, 4), 1) + t[0]->in() + (*o.u)(5, 2);
  node a = {0, up, 3}, b = {&a, dbl, 2};
  struct loc { int (*q)(void); int z; } l = {seven, 2}; union { int (*q)(void); } m; m.q = l.q;
  return r + run(&b, 5) + l.q() * m.q(); }"
#guard lunitOf fnPtrMembers == some ["add", "sub", "inc", "seven", "up", "dbl", "run", "mk", "main"]
#guard coreRun fnPtrMembers == some 84
-- a structure with a `const` member is not assigned to (§6.3.2.1p1), nor is
-- the member (§6.5.16p2); a member has no function type (§6.7.2.1p3); the
-- call has the parameters of the member's type (§6.5.2.2p2)
#guard bothReject "struct s { void (*const h)(int); }; int main(void) { struct s a = {0}, b = {0}; a = b; return 0; }"
#guard bothReject "struct s { void (*const h)(int); }; int main(void) { struct s a = {0}; a.h = 0; return 0; }"
#guard bothReject "struct s { int f(void); }; int main(void) { return 0; }"
#guard bothReject "struct s { int (*f)(void); }; int main(void) { struct s a = {0}; return a.f(1); }"
#guard bothReject "struct s { int f; }; int main(void) { struct s a = {0}; return a.f(); }"
-- a call through a member that is a null pointer is undefined
#guard lunitOf "struct s { int (*f)(void); }; struct s a; int main(void) { return a.f(); }" == some ["main"]
#guard coreRun "struct s { int (*f)(void); }; struct s a; int main(void) { return a.f(); }" == none

/-! ## Functions that return a pointer to a function (§6.7.6.3p1, §6.7.6.3p5) -/

-- `T (*x(params))(params')`, in a definition and in a declaration, and the
-- call of what it returns; the
-- same type by a typedef name is the same declaration (§6.7.8p3, §6.7p4)
def retFnPtr : String := "typedef int op(int, int); struct s { int k; };
static int (*pick(int which))(int, int); void (*act(void))(struct s *);
int add(int a, int b) { return a + b; } int sub(int a, int b) { return a - b; }
void bump(struct s *p) { p->k += 5; }
op *same(op *f) { return f; } int (*same(op *))(int, int);
int main(void) { struct s v = {1}; act()(&v); (*act())(&v); typedef int (*r)(int, int); r (*pp)(int) = pick;
  return pick(1)(3, 4) * 10 + (*pick(0))(9, 4) + same(pick(1))(v.k, 1) + !!pp; }
static int (*pick(int which))(int, int) { return which ? add : sub; }
void (*act(void))(struct s *) { return bump; }"
#guard lunitOf retFnPtr == some ["add", "sub", "bump", "same", "main", "pick", "act"]
#guard coreRun retFnPtr == some 88
-- what is returned is of the type (§6.8.6.4p3, §6.5.16.1p1), and a function
-- returns no function (§6.7.6.3p1)
#guard bothReject "int f(void) { return 1; } int (*g(void))(int) { return f; } int main(void) { return 0; }"
#guard bothReject "int (g(void))(int) { return 0; } int main(void) { return 0; }"
#guard bothReject "int (*g(void))(int); int (*g(void))(void) { return 0; } int main(void) { return 0; }"
-- a parameter `T (*f)(params)` of a declaration that is no definition gets a
-- typedef name (`Ast.protoUnit`)
#guard lunitOf "int g(int (*f)(int)); int g(int (*f)(int)) { return f(1); } int main(void) { return 0; }" == some ["g", "main"]
#guard lunitOf "typedef int op(int); int g(op *f); int g(int (*f)(int)) { return f(1); } int main(void) { return 0; }" ==
  some ["g", "main"]
-- a null pointer returned and called: undefined (§6.5.2.2p1)
#guard lunitOf "int (*g(void))(int) { return 0; } int main(void) { return g()(1); }" == some ["g", "main"]
#guard coreRun "int (*g(void))(int) { return 0; } int main(void) { return g()(1); }" == none

/-! ## Function designators in the initializers of static objects (§6.6p9, §6.7.9p4) -/

-- an address constant may be a pointer to a function: in objects, arrays and
-- structures with static storage duration, of a function defined before or
-- after them (§6.9p5)
def fnTables : String := "typedef int op(int, int); int add(int a, int b) { return a + b; } static op sub, mul;
struct cmd { char c; int (*run)(int, int); const char *name; };
static int (*first)(int, int) = add; static op *const tab[3] = {add, &sub, (mul)};
static const struct cmd cmds[] = {{'+', add, \"add\"}, {'-', sub, \"sub\"}, {.run = mul, .c = '*'}};
op *pick = 1 ? sub : add; op **last = &pick; op *none = 0;
int calc(char c, int a, int b) {
  for (int i = 0; i < 3; i++) if (cmds[i].c == c) return cmds[i].run(a, b); return -1; }
int main(void) { return calc('+', 1, 2) + calc('-', 9, 4) + calc('*', 3, 5) + first(1, 1) +
  tab[1](8, 2) + (*last)(4, 3) + cmds[0].name[1] - 'd' + !none; }
int sub(int a, int b) { return a - b; } int mul(int a, int b) { return a * b; }"
#guard lunitOf fnTables == some ["add", "calc", "main", "sub", "mul"]
#guard coreRun fnTables == some 33
-- the value of an object is no constant (§6.6p9), nor is a call (§6.6p3),
-- and the function has the type the pointer points to (§6.5.16.1p1)
#guard bothReject "int f(void) { return 1; } int (*g)(void) = f; int (*h)(void) = g; int main(void) { return 0; }"
#guard bothReject "int f(void) { return 1; } int g = f(); int main(void) { return 0; }"
#guard bothReject "int f(void) { return 1; } int (*g)(int) = f; int main(void) { return 0; }"
-- `*f` of a function designator is outside there
#guard lunitOf "int f(void) { return 1; } int (*g)(void) = *f; int main(void) { return g(); }" == none

/-! ## The qualifiers of a return type (§6.7.6.3p5) -/

-- a function that returns a pointer to a `const`-qualified type; pointer
-- declarators with `const`; and a `const`-qualified return type, whose
-- unqualified version the function returns
def retConst : String := "static const int table[3] = {10, 20, 30}; static struct dev { int id; } devs[2] = {{4}, {5}};
static const int *entry(int i); const struct dev *dev_get(int i) { return i < 2 ? &devs[i] : 0; }
const int *const *hold(const int *const *p) { return p; } const int three(void); int three(void) { return 3; }
int *const at(int *p) { return p + 1; }
static const int *entry(int i) { if (i == 0) return table; if (i == 1) return &table[1]; return 0; }
const char *name(void) { return \"xyz\"; }
int main(void) { const int *e = entry(1); const int *(*f)(int) = entry; int a[2] = {1, 2};
  return *e + *entry(0) + !entry(5) + dev_get(1)->id + !dev_get(2) + **hold(&e) + *f(0) + three() + *at(a) + name()[2] - 'z'; }"
#guard lunitOf retConst == some ["dev_get", "hold", "three", "at", "entry", "name", "main"]
#guard coreRun retConst == some 72
-- the type is that of the function without the qualifier (§6.7p4), but not
-- without that of the type pointed to
#guard bothReject "int f(void); const int *g(void); int *g(void) { return 0; } int main(void) { return 0; }"
-- what it points to is not modified (§6.5.16p2), nor is the qualifier
-- dropped (§6.5.16.1p1)
#guard bothReject "static int x; const int *g(void) { return &x; } int main(void) { *g() = 1; return 0; }"
#guard bothReject "static int x; const int *g(void) { return &x; } int main(void) { int *p = g(); return 0; }"
-- no array is returned (§6.7.6.3p1)
#guard bothReject "typedef const int row[2]; row g(void); int main(void) { return 0; }"

/-! ## `?:` with structures and unions (§6.5.15p3, p5) -/

-- the second and third operands have the same structure or union type: the
-- value is that of the operand the first one selects, the only one
-- evaluated (§6.5.15p4); objects, `const` or not, calls, assignments and
-- other `?:`; assigned, passed, returned and in an initializer
def condStruct : String := "struct p { int x, y; }; union u { int i; char c[4]; }; static const struct p origin = {3, 4};
static int n; struct p mk(int a) { struct p r = {a, a + 1}; n++; return r; }
int sum(struct p a) { return a.x * 10 + a.y; } struct p pick(int k, struct p a, const struct p *b) { return k ? a : *b; }
int main(void) { struct p a = {1, 2}, b, t[2]; union u v = {7}, w = {.c = {1}}; int r = 0;
  b = a.x ? a : origin; r += sum(b); b = 0 ? a : origin; r += sum(b); struct p c = n ? a : mk(5); r += sum(c);
  t[1] = r ? mk(1) : mk(2); r += sum(r < 0 ? a : r > 50 ? (b = t[1]) : c) + n; v = &r ? v : w; r += v.i;
  r += sum(pick(0, a, &origin)) + sizeof(r ? a : b); r ? a : b; return r; }"
#guard lunitOf condStruct == some ["mk", "sum", "pick", "main"]
#guard coreRun condStruct == some 165
-- of different types, or one that is no structure (§6.5.15p3)
#guard bothReject "struct p { int x; }; struct q { int x; }; int main(void) { struct p a = {1}; struct q b = {1}; 1 ? a : b; return 0; }"
#guard bothReject "struct p { int x; }; int main(void) { struct p a = {1}; 1 ? a : 1; return 0; }"
#guard bothReject "struct p { int x; }; int main(void) { struct p a = {1}; 1 ? a : &a; return 0; }"
-- the value is no lvalue (§6.5.15p4 note 110), and a structure is no
-- first operand (§6.5.15p2)
#guard bothReject "struct p { int x; }; int main(void) { struct p a = {1}, b = {2}; (1 ? a : b) = a; return 0; }"
#guard bothReject "struct p { int x; }; int main(void) { struct p a = {1}; return a ? 1 : 2; }"
-- the operand that is selected is read: undefined where its lifetime has
-- ended or through a null pointer (§6.5.3.2p4), but not the other one
#guard lunitOf "struct p { int x; }; int main(void) { struct p a = {1}, *q = 0; a = a.x ? a : *q; return a.x; }" == some ["main"]
#guard coreRun "struct p { int x; }; int main(void) { struct p a = {1}, *q = 0; a = a.x ? a : *q; return a.x; }" == some 1
#guard coreRun "struct p { int x; }; int main(void) { struct p a = {1}, *q = 0; a = a.x ? *q : a; return a.x; }" == none

/-! ## Bit-fields of the other integer types, and `const` members (§6.7.2.1p5, §6.7.3) -/

-- bit-fields of the character and `short` types, promoted to `int`
-- (§6.3.1.1p2), in units of the size of their type; `const` ones, which an
-- initializer sets
def bfKinds : String := "struct s { short a : 9; unsigned short b : 7; signed char c : 3; unsigned char d : 5; char e : 8; const int f : 4;
  const unsigned g : 6; unsigned short h : 16; }; struct s g0;
int main(void) { struct s v = {-200, 100, -4, 31, 'x', -8, 63, 65535}, *p = &v; int r = 0;
  if (v.a == -200 && v.b == 100 && v.c == -4 && v.d == 31 && v.e == 'x' && v.f == -8 && v.g == 63 && v.h - 65536 < 0) r += 1;
  v.a = 255; v.a++; v.b += 30; v.c = 5; p->d++; v.e = 'a'; p->h = 65537;
  if (v.a == -256 && v.b == 2 && v.c == -3 && v.d == 0 && v.e == 'a' && v.h == 1 && v.f == -8) r += 2;
  if (sizeof(struct s) == 8 && (v.b -= 3) == 127 && --p->c == -4 && p->c-- == -4 && v.c == 3) r += 4;
  struct s w = v; if (w.b == 127 && w.g == 63 && g0.f == 0) r += 8; return r; }"
#guard lunitOf bfKinds == some ["main"]
#guard coreRun bfKinds == some 15
-- in a union, in a block, and by a typedef name of the type (not in the
-- member lists of a block)
#guard lunitOf "typedef unsigned char byte; union u { byte lo : 4; short s : 12; byte b; };
  int main(void) { union u v = {.b = 0xa5}; struct t { const unsigned char x : 2; unsigned char y : 7; } w = {3, 100}; v.lo++; return v.b - 0xa6 + w.x + w.y; }" ==
  some ["main"]
#guard coreRun "typedef unsigned char byte; union u { byte lo : 4; short s : 12; byte b; };
  int main(void) { union u v = {.b = 0xa5}; struct t { const unsigned char x : 2; unsigned char y : 7; } w = {3, 100}; v.lo++; return v.b - 0xa6 + w.x + w.y; }" ==
  some 103
-- bit-fields of the types of a greater rank, laid out (§6.7.2.1p11) and
-- accessed
#guard lunitOf "struct d { short s : 9; int : 0; long long big : 40; unsigned long top : 24; int n; };
  int main(void) { struct d v = {.s = -5, .n = 6}; v.n++; return sizeof(struct d) + v.s + v.n; }" == some ["main"]
#guard coreRun "struct d { short s : 9; int : 0; long long big : 40; unsigned long top : 24; int n; };
  int main(void) { struct d v = {.s = -5, .n = 6}; v.n++; return sizeof(struct d) + v.s + v.n; }" == some 26
#guard lunitOf "struct d { long long big : 40; int n; }; int main(void) { struct d v = {.n = 1}; v.big = 1; return 0; }" == some ["main"]
#guard coreRun "struct d { short s : 9; long long big : 40; unsigned long top : 24; }; int main(void) { struct d v = {0}; v.big = 549755813887; v.big++; v.top = -1; return (v.big == -549755813887 - 1) * 10 + (v.top == 16777215) + (sizeof(+v.big) == 8) + v.s; }" == some 12
-- `const` anonymous structures and unions (§6.7.2.1p13): their members are
-- `const` (§6.5.2.3p3); and `const` before the definition of a member's type
def constAnon : String := "struct v { int tag; union { struct { int x, y; }; int a[2]; }; const struct { int k; union { int m; char c; }; };
  int last; const struct in { int z; } i; }; static struct v g = {1, {{2, 3}}, {4, {5}}, 6, {7}};
int sum(struct v v) { return v.x + v.y * 2 + v.k * 3 + v.m + v.last * 4 + v.tag * 5 + v.i.z; }
int main(void) { struct v l = {1, 2, 3, 4, 5, 6, 7}; const int *p = &l.k; struct in j = l.i; l.y += 1;
  struct w { const union { int q; char r; }; int s; } w = {{8}, 9}; w.s++;
  return sum(g) + sum(l) + *p + j.z + w.q + w.s; }"
#guard lunitOf constAnon == some ["sum", "main"]
#guard coreRun constAnon == some 153
-- a `const` bit-field is not modified (§6.5.16p2), nor a member of a `const`
-- anonymous structure, nor a structure with such members (§6.3.2.1p1)
#guard bothReject "struct s { const int q : 4; }; int main(void) { struct s v = {1}; v.q = 2; return 0; }"
#guard bothReject "struct s { const short q : 4; }; int main(void) { struct s v = {1}, *p = &v; p->q++; return 0; }"
#guard bothReject "struct s { const int q : 4; }; int main(void) { struct s v = {1}, w = {2}; v = w; return 0; }"
#guard bothReject "struct s { const struct { int k; }; }; int main(void) { struct s v = {{1}}; v.k = 2; return 0; }"
#guard bothReject "struct s { const struct { int k; }; int l; }; int main(void) { struct s v = {{1}}, w = {{2}}; v = w; return 0; }"
#guard bothReject "struct s { const struct { int k; }; }; int main(void) { struct s v = {{1}}; int *p = &v.k; return 0; }"
#guard bothReject "int main(void) { struct s { const unsigned char q : 4; int r; } v = {1}, w = {2}; v = w; return 0; }"
-- a width greater than that of the type (§6.7.2.1p4), and the address of a
-- bit-field (§6.5.3.2p1)
#guard bothReject "struct s { char c : 9; }; int main(void) { return 0; }"
#guard bothReject "struct s { short c : 17; }; int main(void) { return 0; }"
#guard bothReject "struct s { long c : 65; }; int main(void) { return 0; }"
#guard bothReject "struct s { const char c : 3; }; int main(void) { struct s v = {1}; return &v.c == 0; }"
-- a `volatile` bit-field, whose accesses are observed (`volBits` below)
#guard lunitOf "struct s { volatile unsigned b : 7; int a; }; int main(void) { struct s v = {.a = 1}; return v.b + v.a; }" == some ["main"]

/-! ## `const` and `register` parameters (§6.7.6.3p2, p7, p15) -/

-- a `const`-qualified parameter is an object that is not modified, and its
-- qualifier is no part of the type of the function (§6.7.6.3p15); an array
-- declarator with `const`, with `static` or not, declares a `const` pointer
-- (§6.7.6.3p7)
def constParams : String := "typedef const int cint; typedef int bin(int, int); struct p { int x, y; };
static int add(int a, int b); static int add(const int a, cint b) { return a + b; }
int sum(const int n, const int a[const], int *const q) { int s = 0; for (int i = 0; i < n; i++) s += a[i]; *q = s; return s; }
int at(const struct p v, int b[const static 2], const char *const s) { struct p w = v; w.x += b[1]; return w.x * v.y + (s[0] == 'a'); }
int main(void) { bin *f = add; int r, a[3] = {1, 2, 3}; struct p v = {4, 5}; const int *const p = a;
  int t = sum(3, p, &r); return t * 10 + r + f(1, 2) + at(v, a, \"a\"); }"
#guard lunitOf constParams == some ["add", "sum", "at", "main"]
#guard coreRun constParams == some 100
-- the parameter is not modified (§6.5.16p2), nor through a pointer to it
-- without the qualifier (§6.5.16.1p1)
#guard bothReject "int f(const int a) { a = 1; return a; } int main(void) { return f(0); }"
#guard bothReject "int f(const int a) { a++; return a; } int main(void) { return f(0); }"
#guard bothReject "int f(int a[const]) { a++; return *a; } int main(void) { int b = 0; return f(&b); }"
#guard bothReject "int f(const int a) { int *p = &a; return *p; } int main(void) { return f(0); }"
#guard bothReject "struct p { int x; }; int f(const struct p a) { a.x = 1; return 0; } int main(void) { struct p v = {1}; return f(v); }"
-- through a pointer converted by a cast it is undefined (§6.7.3p6)
#guard lunitOf "int f(const int a) { const int *p = &a; return *p; } int main(void) { return f(7); }" == some ["f", "main"]
#guard coreRun "int f(const int a) { const int *p = &a; return *p; } int main(void) { return f(7); }" == some 7
-- a `const` where only the outermost array declarator may have it
-- (§6.7.6.2p1), as `restrict`, whose promise the semantics does not look at
-- (§6.7.3.1p6, `pquOk`)
#guard bothReject "int f(int a[2][const 3]) { return 0; } int main(void) { return 0; }"
#guard lunitOf "int f(int a[restrict]) { return *a; } int main(void) { int b = 0; return f(&b); }" == some ["f", "main"]
#guard bothReject "int f(int a[2][restrict 3]) { return 0; } int main(void) { return 0; }"
-- `register` parameters of scalar types: everything but their address
def registerParams : String := "static int f(register int a, register const char *s, register const unsigned k) { register_: ;
  int n = 0; for (int i = 0; s[i]; i++) n += s[i] - '0' + a; a++; return n + a + (int)sizeof a + k; }
int g(register int a[], int b) { int *p = &b; return a[1] + *&a[0] + *p; } int h(register int (*q)(int *, int), int *r) { return q(r, 1); }
int main(void) { int v[2] = {5, 6}; return f(3, \"12\", 2u) + g(v, 2) + h(g, v); }"
#guard lunitOf registerParams == some ["f", "g", "h", "main"]
#guard coreRun registerParams == some 44
-- `&` of one violates a constraint (§6.5.3.2p1), in parentheses, in an
-- initializer, in `sizeof` or under a cast too
#guard bothReject "static int f(register int a) { int *p = &a; return *p; } int main(void) { return f(0); }"
#guard bothReject "static int f(register int a) { return *&(a); } int main(void) { return f(0); }"
#guard bothReject "static int f(register int a) { int *p[1] = {&a}; return 0; } int main(void) { return f(0); }"
#guard bothReject "static int f(register int a) { return sizeof &a; } int main(void) { return f(0); }"
#guard bothReject "static int f(register int *a) { for (int **p = &a; ; ) return 0; } int main(void) { return f(0); }"
-- an object of a block that hides the parameter has an address, but the
-- program is outside
#guard lunitOf "static int f(register int a) { { int a = 2; int *p = &a; return *p; } } int main(void) { return f(0); }" == none
#guard coreRun "static int f(register int a) { { int a = 2; int *p = &a; return *p; } } int main(void) { return f(0); }" == some 2
-- no other storage-class specifier (§6.7.6.3p2); a structure is outside, as
-- its members that are arrays have no use (§6.3.2.1p3)
#guard bothReject "int f(static int a) { return a; } int main(void) { return f(0); }"
#guard bothReject "int f(auto int a) { return a; } int main(void) { return f(0); }"
#guard lunitOf "struct p { int x; }; int f(register struct p a) { return a.x; } int main(void) { struct p v = {1}; return f(v); }" == none

/-! ## Structure and union values in initializer lists (§6.7.9p13, p20) -/

-- an expression of the type of a structure or union member or element
-- initializes it as a whole; one of another type starts the list of its
-- members, without braces (§6.7.9p20); with designators, in nested lists,
-- of unions, `const` objects, the values of calls and of `?:`, and in
-- arrays, also of unknown size (§6.7.9p22)
def wholeInits : String := "struct p { int x, y; }; struct line { struct p from, to; int w; }; union u { struct p s; long l; };
struct wrap { struct line l; union u u; }; static const struct p org = {8, 9};
struct p mk(int a) { struct p r = {a, a * 2}; return r; } int sl(struct line l) { return l.from.x + 2 * l.from.y + 3 * l.to.x + 4 * l.to.y + 5 * l.w; }
int main(void) { struct p a = {1, 2}; int n = 3, r = 0; struct line l1 = {a, org, n}, l2 = {a, 7, 8}, l3 = {.to = a}, l4 = {5, 6, a, 4};
  r += sl(l1) + sl(l2) + sl(l3) + sl(l4); struct wrap w = {l1, {a}}, v = {.l.to = mk(2), 1, .u = w.u}, z = {a, a, 1, a};
  r += sl(w.l) + w.u.s.y + sl(v.l) + v.u.s.x + sl(z.l) + z.u.s.y;
  struct p t[2] = {a, mk(4)}, k[] = {[2] = org, [0] = a, {n}}, m[2][2] = {{a, org}, a, {1}}; r += t[1].y + sizeof k / sizeof k[0] + k[1].x + k[2].y;
  struct line q[3] = {l1, a, a, 1, {org, a}}; r += sizeof q / sizeof q[0] + sl(q[1]) + sl(q[2]) + m[1][0].y;
  struct line o = {.from = org, .from.y = 1}; r += sl(o); struct line c = {n ? a : org, (a = org, a)}; return (r + sl(c)) % 251; }"
#guard lunitOf wholeInits == some ["mk", "sl", "main"]
#guard coreRun wholeInits == some 240
-- an expression of another structure type, or for a member that is no
-- structure (§6.5.16.1p1), and too many (§6.7.9p2)
#guard bothReject "struct p { int x; }; struct q { int x; }; int main(void) { struct q b = {1}; struct { struct p a; } v = {b}; return 0; }"
#guard bothReject "struct p { int x; }; int main(void) { struct p a = {1}; struct p b = {a}; return 0; }"
#guard bothReject "struct p { int x; }; int main(void) { struct p a = {1}; struct { struct p a; } v = {a, 1}; return 0; }"
-- reading a structure that is not initialized at all is undefined where
-- its bytes are used
#guard lunitOf "struct p { int x; }; int main(void) { struct p a; struct { struct p a; int b; } v = {a, 1}; return v.a.x; }" == some ["main"]
#guard coreRun "struct p { int x; }; int main(void) { struct p a; struct { struct p a; int b; } v = {a, 1}; return v.a.x; }" == none
-- a value that is no constant for an object with static storage duration
-- (§6.7.9p4)
#guard bothReject "struct p { int x; }; struct p a = {1}; struct { struct p a; } v = {a}; int main(void) { return 0; }"
-- an array of which the values do not reach the last element is outside
#guard lunitOf "struct p { int x; }; int main(void) { struct p a = {1}, t[3] = {a, a}; return t[2].x; }" == none

/-! ## Constant expressions in member declarations, and `const` before a definition (§6.7.6.2p1, §6.7.2.1p4, §6.7.3p5) -/

-- the size of an array member and the width of a bit-field are integer
-- constant expressions (§6.6p6): with enumeration constants at file scope,
-- operators, casts and `sizeof`; in a block without enumeration constants
def constMembers : String := "enum { N = 3, W = 5 }; struct in { short s; };
struct vm { int st[N * 2], mem[N + 1]; char name[sizeof(int) + 1]; unsigned a : W, b : W - 2; struct { long q[(unsigned char)258]; } z[N]; struct in t[N][1 << 1]; };
struct vm g; int main(void) { enum { M = 9 }; struct loc { int c[2 + 2]; unsigned d : 16 / 4; } l = {{1, 2, 3, 4}, 15};
  g.st[5] = 7; g.mem[N] = 8; g.a = 31; g.b = 9; g.z[2].q[1] = 5; l.d++;
  return sizeof g.st / sizeof(int) * 10 + g.st[5] + g.mem[3] + sizeof g.name + g.a + g.b + g.z[2].q[1] + sizeof g.t / sizeof(short) + l.c[3] + l.d; }"
#guard lunitOf constMembers == some ["main"]
#guard coreRun constMembers == some 127
-- a size that is not greater than zero (§6.7.6.2p1) or no constant
-- (§6.6p6), and a width beyond the type's (§6.7.2.1p4)
#guard bothReject "enum { N = 3 }; struct s { int a[N - 4]; }; int main(void) { return 0; }"
#guard bothReject "int n = 3; struct s { int a[n + 1]; }; int main(void) { return 0; }"
#guard bothReject "enum { N = 30 }; struct s { unsigned a : N + 3; }; int main(void) { return 0; }"
#guard bothReject "enum { N = 3 }; struct s { unsigned a : N - 3; }; int main(void) { return 0; }"
-- an object declared with the definition of its type after `const`, `static`
-- or not, of unknown size too
def constDefs : String := "enum { A, B, OPS }; static const struct { const char *name; int n; } tab[OPS] = {[B] = {\"b\", 2}, [A] = {\"a\", 1}};
const struct pt { int x, y; } org = {3, 4}; static const union { int i; char c; } u = {5}, *up = &u;
static const struct { struct pt p; int k; } list[] = {{{1, 2}, 3}, {{4, 5}, 6}, {.k = 9}};
int main(void) { struct pt p = org; p.x++; const struct pt *q = &org; int r = 0;
  for (unsigned i = 0; i < sizeof list / sizeof list[0]; i++) r += list[i].k + list[i].p.y;
  return r + tab[B].n * 10 + tab[A].name[0] - 'a' + p.x + q->y + up->i; }"
#guard lunitOf constDefs == some ["main"]
#guard coreRun constDefs == some 58
#guard bothReject "static const struct { int a; } v = {1}; int main(void) { v.a = 2; return 0; }"
#guard bothReject "const struct s { int a; } v = {1}; int main(void) { int *p = &v.a; return 0; }"
#guard bothReject "const struct s { int a; } v = {1}; int main(void) { struct s w = v; v = w; return 0; }"
#guard bothReject "static const struct { int a; }; int main(void) { return 0; }"

/-! ## Compound literals (§6.5.2.5)

The values are those clang gives; `tests/Run/compound_literal_lists.c` has
more of them. -/

/-- Whether a program with a compound literal is of the fragment, and what
its core program returns. -/
def litRun (src : String) (r : Int) : Bool := (lunitOf src).isSome && coreRun src == some r

-- structures, unions and arrays, with designators and omitted members
-- (§6.7.9p7, p19, p21), of unknown size (§6.7.9p22), of a string (§6.7.9p14)
def litS : String := "typedef struct { int op; char sign; long arg; } insn; struct p { int x, y; }; "
#guard litRun (litS ++ "insn code[4]; int main(void) { int n = 0; code[n++] = (insn){5, '+'}; code[n++] = (insn){.arg = 7, .op = 2}; return n * 1000 + code[0].op * 100 + code[1].op * 10 + code[1].arg + code[1].sign; }") 2527
#guard litRun (litS ++ "int f(struct p *a, struct p *b) { return a->x * 1000 + a->y * 100 + b->x * 10 + b->y; } int main(void) { return f(&(struct p){1, 2}, &(struct p){.y = 4, .x = 3}); }") 1234
#guard litRun "int sum(const unsigned char *a, int n) { int s = 0; while (n--) s += *a++; return s; } int main(void) { return sum((const unsigned char[]){1, 2, 3, [5] = 300}, 6) * 100 + sizeof (int[]){1, [6] = 2}; }" 5028
#guard litRun "int main(void) { char *s = (char[]){\"abc\"}; s[1]++; return s[1] * 10 + s[3] + sizeof (char[]){\"abc\"}; }" 994
#guard litRun "union u { int i; unsigned char b[4]; }; struct f { unsigned a : 3, b : 5; }; int main(void) { struct f v = (struct f){9, 31}; return (union u){.b = {1, 2}}.i + v.b + v.a; }" 545
#guard litRun (litS ++ "struct l { struct p a, b; }; int main(void) { struct p q = {8, 9}; struct l v = (struct l){q, .b.y = 3}; return v.a.y * 100 + v.b.x * 10 + (struct l){{1, 2}, q}.b.x; }") 908
-- the literal is an lvalue (§6.5.2.5p4): its member, element and address,
-- and an assignment to it
#guard litRun (litS ++ "int main(void) { return ((struct p){1, 2}.x = 40) + *&(struct p){5}.x + (int[]){6, 7}[1]; }") 52
-- a literal in the list of a literal
#guard litRun "struct n { int v; struct n *next; }; int main(void) { int s = 0; for (struct n *p = &(struct n){1, &(struct n){2, &(struct n){3}}}; p; p = p->next) s = s * 10 + p->v; return s; }" 123
-- one object for each literal (§6.5.2.5p5), the same each time it is
-- evaluated in its block (§6.5.2.5p16, example 8)
#guard litRun "int main(void) { int *p = &(int){3}, *q = &(int){3}; *p += 1; return (p != q) * 100 + *p * 10 + *q; }" 143
#guard litRun "struct s { int i; }; int f(void) { struct s *p = 0, *q; int j = 0; again: q = p, p = &((struct s){j++}); if (j < 2) goto again; return p == q && q->i == 1; } int main(void) { return f(); }" 1
-- which keeps its value until the literal is evaluated again (§6.2.4p6)
#guard litRun "struct s { int n, y; }; int main(void) { struct s *p = 0; int n = 0, s = 0; again: n++; p = &(struct s){n, p ? p->y + 10 : 0}; s = s * 100 + p->y; p->y += 5; if (n < 3) goto again; return s; }" 1530
-- a new object in each iteration and each call
#guard litRun "int main(void) { int s = 0; for (int k = 0; k < 3; k++) { int *q = (int[4]){k}; q[1] += k + 1; s = s * 10 + q[0] + q[1] + q[2]++; } return s; }" 135
#guard litRun "int d(int n, const int *up) { const int *m = (int[]){n, n * n}; int b = n ? d(n - 1, m) : 0; return b + m[1] + (up ? up[0] : 0); } int main(void) { return d(3, 0); }" 20
-- in controlling expressions, the clauses of `for`, and substatements,
-- which are blocks (§6.8.4p3, §6.8.5p5)
#guard litRun (litS ++ "int a(struct p v) { return v.x * v.y; } int main(void) { int s = 0, i = 0; while (a((struct p){i, 2}) < 6) i++; do i--; while (a((struct p){i, i}) > 1); if (a((struct p){.x = 1})) s = -1; else s = a((struct p){4, 5}); for (int k = 0; k < (int[3]){[2] = 4}[2]; k += (struct p){.y = 2}.y) if (k) s += a((struct p){k, k}); switch ((int[]){5, 6}[i]) case 6: s += a((struct p){10, 10}); return s; }") 124
-- the identifier of a declaration hides one of an outer scope in its
-- initializer (§6.2.1p7), and a literal that names it is left out
#guard litRun "int main(void) { int x = 1; { int y = x, x = (int){y + 1}; return x; } }" 2
#guard lunitOf "int main(void) { int x = (int){sizeof x}; return x; }" == none
#guard coreRun "int main(void) { int x = (int){sizeof x}; return x; }" == some 4
-- `const` (§6.5.2.5p4): the object may not be modified
#guard bothReject "int main(void) { (const int){1} = 2; return 0; }"
#guard bothReject (litS ++ "int main(void) { (const struct p){1, 2}.x = 2; return 0; }")
-- constraints on the initializers (§6.7.9p2, §6.5.16.1p1), and no literal
-- of an incomplete type or a function type (§6.5.2.5p1)
#guard bothReject (litS ++ "int main(void) { return (struct p){1, 2, 3}.x; }")
#guard bothReject "int main(void) { return (int){1, 2}; }"
#guard bothReject "int main(void) { int *p = (int *){1.0}; return 0; }"
#guard bothReject "struct q; int main(void) { struct q *p = &(struct q){1}; return 0; }"
#guard bothReject "int main(void) { (int (void)){1}; return 0; }"
-- the members a literal leaves out are zero, but another object is not
-- initialized: reading it is undefined (§6.3.2.1p2)
#guard lunitOf (litS ++ "int main(void) { struct p a; return (struct p){a.x}.x; }") == some ["main"]
#guard coreRun (litS ++ "int main(void) { struct p a; return (struct p){a.x}.x; }") == none
-- a pointer to the object of a literal of a block that has ended
-- (§6.2.4p2): here a substatement
#guard lunitOf "int main(void) { int *p; if (1) p = &(int){3}; return *p; }" == some ["main"]
#guard coreRun "int main(void) { int *p; if (1) p = &(int){3}; return *p; }" == none
#guard coreRun "int main(void) { int *p; { p = &(int){3}; } return *p; }" == none
#guard litRun "int main(void) { int *p; p = &(int){3}; return *p; }" 3
-- with objects of a block with static storage duration, whose initializers
-- a literal may not give: in a block its object is automatic (§6.5.2.5p5),
-- so neither its address nor its value is a constant (§6.6p7, p9)
#guard litRun "int f(void) { static int n = 3; int *p = &(int){n++}; { static int n = 1; return *p * 10 + *(int[]){n++}; } } int main(void) { return f() + f(); }" 73
#guard bothReject (litS ++ "int main(void) { static struct p *q = &(struct p){1, 2}; return q->x; }")
#guard bothReject "int main(void) { static int k = (int){1}; return k; }"
-- the names of the objects do not clash with a string literal's array
#guard litRun "int main(void) { const char *e = \"\"; int *p = (int[]){7, 8}; return p[1] * 10 + *e; }" 80

/-! ## Tags declared before their definition, and enumerations defined with a declarator or a member (§6.7.2.2, §6.7.2.3, §6.7.8) -/

-- a typedef name for a structure or union type that is not complete, and
-- for pointers to functions that take pointers to it, completed later
-- (§6.7.2.3p3, p4, p7, p8); the definition of an enumeration in a typedef
-- declaration, at file scope and in a block
def fwdTags : String := "typedef enum { IDLE, RUN = 4, DONE } state_t; typedef enum ev { E0 = DONE, E1 } ev_t, *evp;
typedef struct cell cell; typedef cell *(*prim)(cell *a, int n); struct mach; typedef struct mach mach; struct mach;
struct cell { state_t tag; union { long num; prim fn; struct { cell *car, *cdr; }; }; };
cell nil = { .tag = IDLE }; typedef union val val; union val { int i; char c; }; val *vp;
struct mach { cell c[2]; enum ev e; struct cell *top; val v; };
static cell *second(cell *a, int n) { return n ? a->cdr : &nil; }
static int push(mach *m, cell *c) { m->top = c; return c->tag; }
int main(void) { val w = { .i = 3 }; cell a = { RUN, { .num = 7 } }, b; b.tag = DONE; b.car = &a; b.cdr = &a; vp = &w;
  cell f; f.fn = second; mach m = { .e = E1 }; evp q = &m.e; enum ev z = *q; m.v = *vp;
  prim g = f.fn; int r = push(&m, g(&b, 1)); enum here { H = 9 } h = H; typedef enum { K = 5 } kt; kt k = K;
  return r * 10 + m.top->num + z + m.v.i + (g(&b, 0) == &nil) + sizeof(state_t) + h + k; }"
#guard lunitOf fwdTags == some ["second", "push", "main"]
#guard coreRun fwdTags == some 75
-- an enumeration defined in a member list, whose constants have the scope
-- around it (§6.2.1p4) and may be used after it in the member list
def enumMembers : String := "struct cfg { char name[4]; enum lvl { LOW, MID = 3, HIGH } level; struct { enum { ON = HIGH + 1, OFF } sw; int n[MID]; } in; enum lvl other; } c0 = { \"ab\", HIGH, { OFF, { 1, 2, 3 } }, MID };
static const struct { enum { P, Q } k; int v; } tab[] = { { Q, 5 }, { P, 6 } }; extern enum { X9 = 9 } ext; enum { M1 = 2 } m1 = M1;
static int f(enum lvl l) { switch (l) { case LOW: return 1; case HIGH: return 20; default: return 3; } }
int main(void) { struct { enum { LOW = 7 } a; } b = { LOW }; struct cfg c = c0; c.in.sw = ON; c.level = MID; enum { R = 2, S } r = S, s;
  s = R; return f(c0.level) + f(c.level) + c.in.sw + c0.in.sw + c.in.n[2] + tab[0].k * 10 + tab[1].v + b.a + r + s + m1 + sizeof(c.in.n) / sizeof(int); }"
#guard lunitOf enumMembers == some ["f", "main"]
#guard coreRun enumMembers == some 70
-- a tag of another kind (§6.7.2.3p2); that a tag declares an enumeration is
-- the elaborator's to check (`PEnv.enumTag`)
#guard !elabOk "enum x { A }; struct x; int main(void) { return 0; }"
#guard bothReject "struct x; union x; int main(void) { return 0; }"
#guard !elabOk "int main(void) { enum x { A }; struct x; return 0; }"
#guard !elabOk "struct x; enum x { A }; int main(void) { return 0; }"
#guard bothReject "struct x; union x { int a; }; int main(void) { return 0; }"
-- a second definition (§6.7.2.3p1), and uses that need a complete type
-- (§6.7p7, §6.5.2.3p1, §6.5.3.4p1, §6.7.2.1p3, §6.5.2.2p4)
#guard bothReject "struct x; struct x { int a; }; struct x { int a; }; int main(void) { return 0; }"
#guard bothReject "typedef struct x x; x v; int main(void) { return 0; }"
#guard bothReject "typedef struct x x; int f(x *p) { return p->a; } struct x { int a; }; int main(void) { return 0; }"
#guard bothReject "typedef struct x x; int main(void) { return sizeof(x); }"
#guard bothReject "typedef struct x x; struct x { x a; int b; }; int main(void) { return 0; }"
#guard bothReject "typedef struct x x; int f(x a); int main(void) { x *p = 0; return f(*p); }"
-- identifiers declared twice (§6.7p3), more than one type specifier
-- (§6.7.2p2), a member declaration that declares no member (§6.7.2.1p2),
-- and an enumeration used before it is defined (§6.2.1p7, §6.7.2.3p3)
#guard bothReject "typedef enum { A, B } A; int main(void) { return 0; }"
#guard bothReject "typedef enum { A, B } t; int A; int main(void) { return 0; }"
#guard bothReject "typedef unsigned enum { A, B } t; int main(void) { return 0; }"
#guard bothReject "struct s { enum { A } a; enum { A } b; }; int main(void) { return 0; }"
#guard bothReject "struct s { enum e { A }; int b; }; int main(void) { return 0; }"
#guard bothReject "struct s { int a[A]; enum { A = 2 } b; }; int main(void) { return 0; }"
#guard bothReject "struct s { enum e x; enum e { A } b; }; int main(void) { return 0; }"
-- an enumeration stays where the identifiers it declares are mentioned
-- before it, here one of an enclosing scope: outside
#guard lunitOf "enum { A = 3 }; int main(void) { struct { int a[A]; enum { A = 5 } b; } s; return sizeof s.a / sizeof(int) + A; }" == none
#guard coreRun "enum { A = 3 }; int main(void) { struct { int a[A]; enum { A = 5 } b; } s; return sizeof s.a / sizeof(int) + A; }" == some 8
-- an incomplete type that no declaration completes is outside where a
-- pointer to it is passed
#guard lunitOf "typedef struct x x; x *p; int main(void) { return 0; }" == none

/-! ## `static inline` functions (§6.7.4) -/

-- `inline` with `static`, in any order and more than once (§6.7.4p5), on
-- declarations and definitions: the function is as without it (§6.7.4p6, p7)
def staticInline : String := "static inline int sq(int x); typedef int bin(int); static inline unsigned long rotl(unsigned long x, int n) { return x << n | x >> (64 - n); }
inline static int sq(int x) { return x * x; } static inline inline void set(int *p, int v) { *p = v; } static const inline int five(void) { return 5; }
static inline int twice(int x), thrice(int x); static int twice(int x) { return 2 * x; } static inline int thrice(int x) { return 3 * x; }
static inline bin *pick(int c) { return c ? sq : twice; } static inline int (*pick2(void))(int) { return thrice; }
int main(void) { int a; set(&a, 3); return sq(a) + (int)rotl(1ul << 63, 3) + five() * 10 + pick(1)(4) + pick(0)(5) + pick2()(1); }"
#guard lunitOf staticInline == some ["rotl", "sq", "set", "five", "twice", "thrice", "pick", "pick2", "main"]
#guard coreRun staticInline == some 92
-- `inline` for what is no function (§6.7.4p2) and for `main` (§6.7.4p4)
#guard bothReject "static inline int x = 1; int main(void) { return x; }"
#guard bothReject "static inline struct s { int a; } v; int main(void) { return 0; }"
#guard bothReject "typedef inline int t; int main(void) { return 0; }"
#guard bothReject "int main(void) { static inline int f(void); return 0; }"
#guard bothReject "static int g(inline int x) { return x; } int main(void) { return g(0); }"
#guard bothReject "static inline int main(void) { return 0; }"
#guard bothReject "inline int main(void) { return 0; }"
#guard bothReject "struct s { inline int a; }; int main(void) { return 0; }"
-- an inline definition of a function with external linkage (§6.7.4p7) is
-- outside, with `extern`, which makes it an external definition, too
#guard lunitOf "inline int f(void) { return 1; } extern int f(void); int main(void) { return f(); }" == none
#guard lunitOf "extern inline int f(void) { return 1; } int main(void) { return f(); }" == none
#guard coreRun "extern inline int f(void) { return 1; } int main(void) { return f(); }" == some 1
-- its constraints: it defines no modifiable object with static storage
-- duration and names nothing with internal linkage (§6.7.4p3); a
-- `static inline` function may do both
#guard bothReject "inline int f(void) { static int n; return ++n; } int main(void) { return f(); }"
#guard bothReject "static int g; inline int f(void) { return g; } int main(void) { return f(); }"
#guard bothReject "static int h(void) { return 1; } inline int f(void) { return h(); } int main(void) { return f(); }"
def inlineStatics : String := "static int g = 4; static inline int f(void) { static int n; return ++n + g; } int main(void) { return f() + f(); }"
#guard lunitOf inlineStatics == some ["f", "main"]
#guard coreRun inlineStatics == some 11

/-! ## Designators through anonymous members, and overridden initializers of unions (§6.7.2.1p13, §6.7.9p17–p19) -/

-- a member of an anonymous structure or union is designated as a member of
-- the type that contains it (§6.7.2.1p13); the initializers after it go on
-- there (§6.7.9p17, p20)
def anonDesig : String := "struct v { int tag; union { struct { int x, y; }; int a[2]; struct { unsigned char lo, hi; } b; }; const struct { int k; union { short s; unsigned short f; }; }; int last; };
struct v g = { 1, .y = 7, .k = 8, 5 }, h = { .y = 7, .k = 8, .tag = 9 }, t[2] = { [1].b.hi = 2, [0].a[1] = 4, 9, [0].x = 3 };
union w { struct { int p; int q; }; long whole; }; static union w gw = { .q = 3 }; struct o { union { struct { int m; } in; int z; }; int n; } go = { .in.m = 6, 7 };
int main(void) { struct v l = { .a = { 5, 6 }, .last = 2 }, n = { .last = 1, .k = 4, 3 }; union w w = { .p = 1, 4 }; struct o a[] = { { .z = 1 }, { .n = 2 }, [3] = { .in = { 8 } } };
  int r = g.tag + g.y * 2 + g.k * 3 + g.s + g.x; r += h.x + h.a[1] + h.k + h.tag + h.last; r += t[1].x + t[0].x + t[0].y + t[0].k; r += gw.p + gw.q + go.in.m + go.n;
  r += l.x + l.y + l.last + l.k + n.k + n.s + n.last; r += w.p + w.q; return (r + a[0].z + a[1].n + a[3].z + sizeof a / sizeof a[0]) % 251; }"
#guard lunitOf anonDesig == some ["main"]
#guard coreRun anonDesig == some 147
-- an initializer for another member of a union overrides all that was
-- listed for the union (§6.7.9p19), nested unions and bit-fields too, and
-- the rest of the new member is zero (§6.7.9p21)
def unionOver : String := "struct in { int a[2]; int b; }; union u { struct in s; long l; unsigned char c[8]; }; union f { struct in s; long l; unsigned char c[8]; struct { unsigned lo : 4, hi : 4; } f; }; struct z { union u u; int z; union u v; };
static union u g1 = { .l = -1, .c = { 1 } }; static struct z g2 = { .u.l = -1, .u.c[0] = 3, .z = 1 }; static union u g3 = { .c = { 1, 2, 3 }, .s.b = 5 }, *gp = &g3;
static struct z g4[2] = { [1] = { .v.l = 9, .z = 4, .v.s = { { 1, 2 }, 3 }, .v.s.a[0] = 7 }, [0].u.s.b = 1, [0].u.l = 6, 2 };
static int n; static int bump(void) { return ++n; }
int main(void) { union u a = { .l = -1, .c = { 1 } }; struct z b = { .u.l = -1, .u.c[0] = 3, .z = 1 }; union u c = { .c = { 1, 2, 3 }, .s.b = 5 }; union f d = { .l = 9, .f.hi = 5, .f.lo = 1 };
  union f e = { .f.lo = 3, .l = 5, .l = 6 }; struct z k = { .v = c, .v.l = 4, .u.c = { [7] = 1 }, .u.s = { .b = 2 } }; union u q = { .l = bump(), .c[1] = 1 }; struct { union { int i; char ch; }; int j; } m = { .i = -1, .ch = 2, 3 };
  int r = g1.c[0] + g1.c[1] + g1.c[7] + g2.u.c[0] + g2.u.c[1] + g2.z + gp->s.a[0] + gp->s.b + g4[1].v.s.a[0] * 2 + g4[1].v.s.a[1] + g4[1].v.s.b + g4[1].z + (int)g4[0].u.l + g4[0].z;
  r += a.c[0] + a.c[7] + b.u.c[0] + b.u.c[1] + b.z + b.v.s.b + c.s.a[0] + c.s.b + d.f.hi * 2 + d.f.lo + (int)e.l + (int)k.v.l + k.u.s.a[0] + k.u.s.b + k.z + q.c[0] + q.c[1] + n * 0; return r + m.ch + m.j; }"
#guard lunitOf unionOver == some ["bump", "main"]
#guard coreRun unionOver == some 80
-- a designator of no member of the object (§6.7.9p7), a member declaration
-- that declares nothing (§6.7.2.1p2, p13), too many initializers
-- (§6.7.9p2), and a value that may not initialize its member (§6.7.9p11)
#guard bothReject "struct v { int t; union { int x; }; }; int main(void) { struct v a = { .z = 1 }; return a.x; }"
#guard bothReject "struct v { int t; struct { int x; } n; }; int main(void) { struct v a = { .x = 1 }; return a.t; }"
#guard bothReject "struct v { int t; struct s { int x; } ; }; int main(void) { struct v a = { .x = 1 }; return a.t; }"
#guard bothReject "struct v { union { int x; int y; }; int z; }; int main(void) { struct v a = { .y = 1, 2, 3 }; return a.z; }"
#guard bothReject "struct v { union { int x; int *y; }; int z; }; int main(void) { struct v a = { .x = 1, .y = 2 }; return a.z; }"
-- an overridden initializer of an object with static storage duration is a
-- constant expression too (§6.7.9p4), which the elaborator does not ask
#guard lunitOf "union u { int a; char c; }; int n; union u g = { .a = n, .c = 1 }; int main(void) { return 0; }" == none
-- a flexible array member is not initialized (§6.7.2.1p18)
#guard bothReject "struct f { int n; int d[]; }; struct f g = { .d = { 1 } }; int main(void) { return 0; }"

/-! ## Assignment of structures with arrays of arrays -/

-- a structure whose members are arrays of arrays, and of arrays of
-- structures, is modifiable (§6.3.2.1p1), unless a member of an element is
-- `const`, however deep
def asgDeep : String := "typedef struct { int m[2][3]; } mat; typedef struct { mat a[2][2]; unsigned long long r[4]; } deep;
static mat add(mat a, mat b) { for (int i = 0; i < 2; i++) for (int j = 0; j < 3; j++) a.m[i][j] += b.m[i][j]; return a; }
static void put(deep *d, deep s) { *d = s; }
int main(void) { mat r = {{{1, 2, 3}, {4, 5, 6}}}, z; z = add(r, r); r = add(z, r); deep d = {0}, e; d.a[1][0] = r; put(&e, d); d.a[0][1] = e.a[1][0]; e = d; return e.a[0][1].m[1][2] + e.a[1][0].m[0][1] + (int)e.r[3]; }"
#guard lunitOf asgDeep == some ["add", "put", "main"]
#guard coreRun asgDeep == some 24
#guard bothReject "struct s { int a; const int b; }; struct t { struct s x[2][2]; }; int main(void) { struct t a = {0}, b = {0}; a = b; return 0; }"

/-! ## Comparisons of pointers to functions -/

-- `==` and `!=` of a pointer to a function with a null pointer constant, 0
-- or `(void *)0`, and with another of the same type (§6.5.9p2, p5, p6); as
-- operands of `!`, `&&`, `||` and `?:` (§6.5.3.3p5, §6.5.13p3, §6.5.15p3, p6)
def fnCmp : String := "typedef int (*op)(int); struct act { op f; int n; };
static int inc(int x) { return x + 1; } static int dbl(int x) { return 2 * x; } static void nop(void) { }
static struct act tab[3] = { { inc, 1 }, { 0, 2 }, { dbl, 3 } };
static op pick(int c) { return c ? (c > 1 ? inc : dbl) : (void *)0; }
static int run(const struct act *a, int x) { if (a->f == ((void *)0) || !a->f(x)) return 100; return a->f(x); }
int main(void) { op g = inc; void (*n)(void) = 0; int r = 0; for (int i = 0; i < 3; i++) r += run(&tab[i], 4);
  r += (g == inc) + 2 * (g != dbl) + 4 * ((void *)0 != g) + 8 * (0 == n) + 16 * !n + 32 * (g && !n) + 64 * (pick(0) == 0);
  g = r > 0 ? (void *)0 : g; r += (g == 0) + (pick(1) == tab[2].f) + (pick(2) == &inc) + (*pick(2) == inc); n = nop; return r - (n == nop ? 100 : 0); }"
#guard lunitOf fnCmp == some ["inc", "dbl", "nop", "pick", "run", "main"]
#guard coreRun fnCmp == some 144
-- pointers to functions of other types, and to an object (§6.5.9p2), and the
-- relational operators, which take pointers to objects (§6.5.8p2)
#guard bothReject "int f(void) { return 0; } int g(int a) { return a; } int main(void) { return f == g; }"
#guard bothReject "int f(void) { return 0; } int main(void) { int x = 0, *p = &x; return f == p; }"
#guard bothReject "int f(void) { return 0; } int main(void) { void *p = 0; return f == p; }"
#guard bothReject "int f(void) { return 0; } int g(void) { return 1; } int main(void) { return f < g; }"
#guard bothReject "int f(void) { return 0; } int main(void) { return f > (void *)0; }"
#guard bothReject "int f(void) { return 0; } int main(void) { int *p = 0; return (1 ? f : p) == 0; }"

/-! ## `sizeof` of what is in scope in integer constant expressions -/

-- `sizeof` of objects, elements and members, and of typedef and tagged
-- types, in the values of enumerators, the sizes of arrays, static
-- assertions and `case` labels through enumerators (§6.6p6, §6.5.3.4p2), at
-- file scope and in blocks
def szConst : String := "typedef struct block { struct block *next; unsigned size; char tag[6]; } block_t; typedef unsigned long long word;
enum { HEAP = 256, BW = sizeof(word) / 2 }; static block_t heap[HEAP / sizeof(block_t)]; static short tab[] = { 3, 1, 4, 1, 5 };
enum { NTAB = sizeof tab / sizeof tab[0], NHEAP = sizeof heap / sizeof *heap }; static int copy[NTAB + sizeof heap[0].tag]; typedef int row_t[sizeof(struct block) / sizeof(int)];
_Static_assert(sizeof(block_t) == 24 && _Alignof(block_t) == 8 && sizeof copy == 44, \"layout\");
static int pick(int x) { struct p { char c; int v[3]; } s, *q = &s; enum { A = sizeof s, B = sizeof q->v / sizeof(q->v)[0], C = sizeof(struct p) + 1, D = _Alignof(struct p) + sizeof(row_t) };
  switch (x) { case A: return 1; case B: return 2; case C: return 3; case D: return 4; case NTAB: return 5; default: return 6; } }
int main(void) { static const unsigned char msg[] = { 9, 8, 7 }; enum { N = sizeof msg / sizeof msg[0], M = N * (sizeof(word)) }; int a[N], b[sizeof a / sizeof a[0] + 1], sum = 0;
  for (int i = 0; i < N; i++) { enum { K = sizeof i }; char z[K * 2]; a[i] = msg[i]; sum += a[i] + (int)sizeof z; } { typedef char word; enum { M = sizeof(word) }; char w[M]; sum += sizeof w + M; }
  b[N] = 1; return sum + b[N] + M + BW + NHEAP + pick(16) + pick(3) * 2 + pick(17) + pick(28) + pick(5) + pick(99); }"
#guard lunitOf szConst == some ["pick", "main"]
#guard coreRun szConst == some 112
-- an object that is not in scope yet (§6.2.1p7), an incomplete type
-- (§6.5.3.4p1), a function (§6.5.3.4p1), a value that is no constant
-- (§6.6p6) and a static assertion that fails (§6.7.10p2)
#guard bothReject "int main(void) { enum { N = sizeof a }; int a[2]; return N; }"
#guard bothReject "struct s; enum { N = sizeof(struct s) }; int main(void) { return N; }"
#guard bothReject "int f(void) { return 1; } enum { N = sizeof f }; int main(void) { return N; }"
#guard bothReject "int main(void) { int a[2] = { 1, 2 }; enum { N = a[0] }; return N; }"
#guard bothReject "typedef int t; _Static_assert(sizeof(t) == 8, \"no\"); int main(void) { return 0; }"
-- two enumerators of the same value in `case` labels (§6.8.4.2p3)
#guard bothReject "int main(void) { int a[2]; switch (3) { enum { A = sizeof a, B = sizeof(long) }; case A: return 1; case B: return 2; } return 0; }"
-- a type declared in a block hides a typedef name there (§6.2.1p4)
#guard bothReject "typedef int t; int main(void) { int t = 1; enum { N = sizeof(t) + 0 }; struct s { t x; }; return N; }"

/-! ## Typedef names in the member lists of blocks -/

-- the members of a structure defined in a block may be of types that
-- typedef names in scope name (§6.7.8p3), those of the block and of the
-- parameters' scope among them, and arrays of constant sizes (§6.7.6.2p1)
def tdMember : String := "typedef unsigned char u8; typedef enum { IDLE, BUSY = 5, DONE } state_t; typedef int (*act)(int); typedef struct { short x, y; } pt; enum { CAP = 4 };
static int twice(int v) { return 2 * v; } static int neg(int v) { return -v; }
static int fill(int n, const pt *from) { struct { pt p; int d; } stack[CAP * 2]; int top = 0, r = 0; stack[top].p = *from; stack[top++].d = n;
  while (top) { pt q = stack[--top].p; int d = stack[top].d; r += q.x + q.y; if (d) { stack[top].p = q; stack[top].p.x++; stack[top++].d = d - 1; } } return r; }
int main(void) { static const struct { state_t from, to; act f; u8 bytes[CAP]; } script[] = { { IDLE, BUSY, twice, { 1, 2 } }, { BUSY, DONE, neg, { 3, [3] = 4 } }, { DONE, IDLE, 0, { 5 } } };
  typedef short u8; struct in { u8 v; struct { state_t s; u8 w[2]; } n; union { u8 a; int b; }; }; struct in z = { 7, { DONE, { 1, 2 } }, { .b = 70000 } }; int r = 0;
  for (unsigned i = 0; i < sizeof script / sizeof script[0]; i++) { r += script[i].from * 3 + script[i].to; if (script[i].f != 0) r += script[i].f(10); for (int j = 0; j < CAP; j++) r += script[i].bytes[j]; }
  { typedef long state_t; struct in2 { state_t s; }; r += sizeof(struct in2); } pt o = { 1, 2 }; r += fill(3, &o); return r + z.v + z.n.s + z.n.w[1] + (z.b == 70000) + (z.a == 4464) + sizeof(struct in) / 4; }"
#guard lunitOf tdMember == some ["twice", "neg", "fill", "main"]
#guard coreRun tdMember == some 116
-- a parameter hides a typedef name in the body (§6.2.1p4)
#guard bothReject "typedef int t; int f(int t) { struct { t x; } s = { 1 }; return s.x; } int main(void) { return f(1); }"
#guard bothReject "int main(void) { struct { unknown x; } s; return 0; }"

-- `(void *)0` assigned to, passed as, returned as and initializing a pointer
-- to a function (§6.5.16.1p1, §6.5.2.2p7, §6.8.6.4p3, §6.7.9p11)
def fnNull : String := "typedef int (*op)(int); struct act { op f; int n; }; static int inc(int x) { return x + 1; }
static struct act tab[2] = { { ((void *)0), 1 }, { inc, 2 } }; static op cur = (void *)0;
static op none(void) { return (void *)0; } static int use(op f) { return f ? f(1) : 7; }
int main(void) { op g = (void *)0, h = inc; struct act a = { (void *)0, 3 }; int r = !cur + !g + (a.f == (void *)0); cur = inc; h = (void *)0; g = cur;
  a.f = tab[1].f; tab[1].f = (void *)0; r += !h + (g != 0) + !tab[1].f; return r + use((void *)0) + use(g) + (none() == 0) + a.f(10); }"
#guard lunitOf fnNull == some ["inc", "none", "use", "main"]
#guard coreRun fnNull == some 27
#guard bothReject "int f(void) { return 0; } int main(void) { void *p = 0; int (*g)(void) = p; return g == 0; }"
#guard bothReject "int f(void) { return 0; } int main(void) { void *p = f; return p == 0; }"
#guard bothReject "int main(void) { int (*g)(void); g = (void *)1; return 0; }"

-- a definition with an identifier list (§6.9.1p6): a call is of the fragment
-- where the promoted type of each argument is that of the parameter (§6.5.2.2p6)
#guard coreRun "int f(a, p) short a; char *p; { return a + *p; } int main(void) { char c = 5; return f(c, &c) + f(70000, \"\"); }" == some 4474
#guard lunitOf "int f(a) int a; { return a; } int main(void) { return f(1.0); }" == none
#guard lunitOf "int f(a) int a; { return a; } int main(void) { return f(1L); }" == none
#guard lunitOf "int f(p) int *p; { return p == 0; } int main(void) { return f(0); }" == none
#guard lunitOf "int f(p) void *p; { return p == 0; } int main(void) { int a; return f(&a); }" == none
#guard (lunitOf "int f(void *p) { return p == 0; } int main(void) { int a; return f(&a); }").isSome
#guard (lunitOf "int f(p) void *p; { return p == 0; } int main(void) { char a; return f(&a); }").isSome

/-! ## Pointers to arrays -/

-- `T (*p)[n]`, also in arrays, structures, typedefs and block statics, a
-- pointer to a pointer to an array, and declarators in parentheses (§6.7.6p6,
-- §6.7.6.1p1, §6.7.6.2p3), moved and subtracted by whole arrays (§6.5.6p8, p9)
def ptrArr : String := "enum { W = 4 }; static int grid[3][W]; static const char words[2][6] = { \"alpha\", \"beta\" }; static int (*grow)[W] = grid; typedef int (*rowp)[W];
struct view { int (*rows)[W]; int n; }; static int total(struct view v) { int s = 0; for (int i = 0; i < v.n; i++) for (int j = 0; j < W; j++) s += v.rows[i][j]; return s; }
int main(void) { for (int i = 0; i < 3; i++) for (int j = 0; j < W; j++) grid[i][j] = i * W + j; int (*row)[W] = grid + 1, r; r = (*row)[2] + row[1][3] + *(*(grid + 2) + 1);
  const char (*w)[6] = &words[1]; int (*two[2])[4] = { grid, grid + 2 }; int (**pp)[W] = &row; rowp q = &grid[2]; int (*one) = &grid[0][1]; int cube[2][3][W] = { { { 0 }, { 1, 2 } }, { { 3 } } }; int (*c)[3][W] = cube; c++;
  static int (*keep)[W] = &grid[1]; struct view v = { row, 2 }; r += (int)(row - grid) + (int)((row + 1) - grid) + sizeof *row / sizeof(int) + sizeof *c / sizeof **c; r += (*w)[1] - 'a' + two[1][0][1] + (**pp)[0] + (*q)[3] + *one + c[0][0][0] + c[-1][1][1];
  row++; return r + total(v) + (row == two[1]) + (*keep)[1] + grow[0][3]; }"
#guard lunitOf ptrArr == some ["total", "main"]
#guard coreRun ptrArr == some 139
-- a pointer to an array of another size, or of elements without the
-- qualifier (§6.7.6.1p2, §6.5.16.1p1), and an array size that is not positive
#guard bothReject "int main(void) { int a[2][3]; int (*p)[4] = a; return p == 0; }"
#guard bothReject "int main(void) { int (*p)[0]; return 0; }"
#guard bothReject "int main(void) { int n = 3; int (*p)[n]; return 0; }"

-- casts to types that typedef names name in integer constant expressions
-- (§6.6p6, §6.7.8p3), and `offsetof` (§7.19p3) in the initializers of
-- objects with static storage duration (§6.7.9p4)
def offInit : String := "typedef unsigned long size_t; typedef short s16; typedef unsigned char u8; struct in { int a; char t[6]; }; struct cfg { char name[10]; s16 port; struct in in, two; int *p; };
_Static_assert((size_t)-1 > 0 && (s16)65535 == -1 && (u8)300 == 44, \"casts\"); enum { K = (u8)(256 + sizeof(struct cfg)) }; static int tab[(size_t)3];
struct field { const char *key; size_t off, size; }; static const struct field fields[] = { { \"name\", (size_t)&((struct cfg *)0)->name, sizeof(((struct cfg *)0)->name) }, { \"port\", ((size_t)&((struct cfg *)0)->port), 2 }, { \"in\", (size_t)&((struct cfg *)0)->two.t, 1 }, { \"p\", (size_t)&(*(struct cfg *)0).p, sizeof(int *) } };
static unsigned end = (unsigned)&((struct cfg *)0)->p + 8;
int main(void) { struct cfg c = { \"ab\", 5, { 1, \"xy\" }, { 2, \"pqrs\" }, 0 }; int r = 0; for (unsigned i = 0; i < sizeof fields / sizeof fields[0]; i++) r += (int)(fields[i].off + fields[i].size);
  char *b = (char *)&c; r += *(s16 *)(b + fields[1].off) + (b[fields[2].off] == 'p'); return r + K + (int)(sizeof tab / sizeof tab[0]) + end; }"
#guard lunitOf offInit == some ["main"]
#guard coreRun offInit == some 204
-- the address of an object is no integer constant (§6.6p8), nor has an
-- offset a value that its type does not represent (§6.3.2.3p6), nor one
-- made by moving a pointer that points into no object (§6.5.6p8), unless the
-- whole is what `offsetof` stands for: of type `size_t` (§7.19p3)
#guard bothReject "int x; long y = (long)&x; int main(void) { return y == 0; }"
#guard lunitOf "struct s { char a[300]; char b; }; unsigned char o = (unsigned char)&((struct s *)0)->b; int main(void) { return o; }" == none
#guard lunitOf "struct s { int a[3]; }; long o = (long)&((struct s *)0)->a[1]; int main(void) { return o; }" == none
#guard coreRun "struct s { int a[3]; }; unsigned long o = (unsigned long)&((struct s *)0)->a[1]; int main(void) { return o; }" == some 4
#guard lunitOf "struct s { int a[3]; }; unsigned long o = (unsigned long)&((struct s *)0)->a[3]; int main(void) { return o; }" == none

-- a member of a structure or union value that is no lvalue (§6.5.2.3p3):
-- of the result of an assignment, of `?:` and of a comma
def rvMember : String := "struct in { short h; char *s; }; struct P { int x; long y; struct in i; char c[3]; }; union U { int a; unsigned char b[4]; };
static struct P a = { 1, 2, { 3, \"k\" }, \"ab\" }, b = { 10, 20, { 30, \"z\" }, \"cd\" }; static struct P mk(int n) { struct P r = { n, n + 1, { 7, \"q\" }, \"xy\" }; return r; }
int main(void) { struct P t, u, *p = &t; union U v = { 5 }, w = { 9 }; int n = 0, r = 0;
  r += (n ? a : b).x; r += (int)(t = a).y; r += (n++, *p).i.h; r += (n ? *p : b).i.s[0] == 'k'; r += (t = u = b).i.h; r += (v = w).a;
  if ((t = mk(40)).y == 41) r += t.x; r += (r > 0 ? (t.x = 3, t) : u).x; r += (t.i = b.i).h + ((u = t).i.s == t.i.s); return r; }"
#guard lunitOf rvMember == some ["mk", "main"]
#guard coreRun rvMember == some 129
-- a member of the value is no lvalue: it cannot be assigned (§6.5.16p2)
#guard bothReject "struct P { int x; } a, b; int main(void) { (a = b).x = 3; return 0; }"
#guard bothReject "struct P { int x; } a, b; int main(void) { return *&(1 ? a : b).x; }"
-- the surface value, a value of the member's type; the assignment and
-- another modification of the object are unsequenced (§6.5p2); a bit-field
-- of a value is promoted (§6.3.1.1p2)
def asgB : Ast.Expr := setB g' (.unary "*" pg')
#guard qty dm σB (mem asgB "c") matches some (.rv (.int .int))
#guard bval (mem asgB "c") (mem g' "c") == some (7, 7)
#guard bval (mem (.comma (setB (mem g' "c") (c 9)) g') "c") (mem g' "c") == some (9, 9)
#guard bval (mem (.cond (c 0) g' (.unary "*" pg')) "c") (c 1) == some (7, 1)
#guard bunseq (bin .add (mem asgB "c") (setB (mem g' "c") (c 1)))
-- the whole structure has the bits of its bit-fields
#guard bunseq (bin .add (mem asgB "c") (setB (mem g' "a") (c 1)))
#guard qty dm σB (mem asgB "a") matches some (.rv (.int .int))
-- an object must be initialized to have a member's value (§6.3.2.1p2)
#guard lunitOf "struct P { int x, y; }; int main(void) { struct P a, b; b.x = 1; return (a = b).y; }" == some ["main"]
#guard coreRun "struct P { int x, y; }; int main(void) { struct P a, b; b.x = 1; return (a = b).y; }" == none
#guard coreRun "struct P { int x, y; }; int main(void) { struct P a, b; b.x = 1; return (a = b).x; }" == some 1
-- an array member needs an object of its own (§6.2.4p8, §6.3.2.1p3): not in
-- the fragment
#guard lunitOf "struct P { char c[3]; }; int main(void) { struct P a = { \"ab\" }, b = a; return (a = b).c[0]; }" == none
-- nor is the value of an assignment through a pointer: the elaborator
-- would evaluate the pointer twice
#guard lunitOf "struct P { int x; }; int main(void) { struct P a = { 1 }, b = { 2 }, *p = &a; return (*p = b).x; }" == none
#guard coreRun "struct P { int x; }; int main(void) { struct P a = { 1 }, b = { 2 }, *p = &a; return (*p = b).x; }" == some 2

-- alignment specifiers of members (§6.7.5): with a type name and a
-- constant expression, the strictest of several (§6.7.5p6), `_Alignas(0)`,
-- in structures, unions, anonymous ones, after bit-fields and in a block
def alMem : String := "typedef struct { long long l; long double d; } max; enum { A = 8 };
typedef struct block { unsigned long size; _Alignas(max) struct block *next; char tag; } block_t;
struct s { char c; _Alignas(A) char d; char e; _Alignas(int) const char f; }; union u { _Alignas(8) char c; short s; };
struct b { unsigned p : 3; const _Alignas(4) _Alignas(short) char r; unsigned v : 5; }; struct w { char a; _Alignas(4) struct { char p, q; }; _Alignas(0) char z; };
static int off(const void *b, const void *m) { return (int)((const char *)m - (const char *)b); }
int main(void) { static block_t pool[2]; struct s s = { 1, 2, 3, 4 }; struct b b = { 5, 7, 21 }; struct w w = { 1, { 2, 3 }, 4 };
  struct t { char a; _Alignas(16) char b; } t = { 1, 2 }; pool[0].next = &pool[1]; pool[1].tag = 3; b.v++;
  return off(pool, &pool[0].next) + pool[0].next->tag + off(&s, &s.d) + off(&s, &s.f) + s.d + s.f + off(&b, &b.r) + b.p + b.r + b.v
    + off(&w, &w.q) + w.q + off(&w, &w.z) + off(&t, &t.b) + t.b + (int)(sizeof(union u) + _Alignof(block_t) + sizeof t); }"
#guard lunitOf alMem == some ["off", "main"]
#guard coreRun alMem == some 171
-- none for a bit-field, not even `_Alignas(0)` (§6.7.5p2); an alignment is
-- 0 or one the implementation has (§6.7.5p3), not less than the type's
-- (§6.7.5p4), of an array that of its elements
#guard bothReject "struct s { _Alignas(8) int b : 3; }; int main(void) { return 0; }"
#guard bothReject "struct s { _Alignas(0) int b : 3; }; int main(void) { return 0; }"
#guard bothReject "struct s { _Alignas(3) char b; }; int main(void) { return 0; }"
#guard bothReject "struct s { _Alignas(32) char b; }; int main(void) { return 0; }"
#guard bothReject "struct s { _Alignas(2) int b; }; int main(void) { return 0; }"
#guard bothReject "struct s { int n; _Alignas(short) int b[]; }; int main(void) { return 0; }"
#guard bothReject "struct s { _Alignas(1) struct { int b; }; }; int main(void) { return 0; }"
#guard bothReject "typedef _Alignas(0) int t; int main(void) { return 0; }"
#guard bothReject "int f(_Alignas(0) int x) { return x; } int main(void) { return f(0); }"
#guard bothReject "_Alignas(0) int f(void) { return 0; } int main(void) { return f(); }"
#guard bothReject "int main(void) { register _Alignas(0) int x = 0; return x; }"
-- the weaker of two specifiers has no effect (§6.7.5p6)
#guard lunitOf "struct s { _Alignas(1) _Alignas(int) int b; }; int main(void) { return 0; }" == some ["main"]

/-! ### Floating types: objects, constants, loads, stores -/

-- objects, members, elements, parameters, results and constants of the
-- types `float` and `double` (§6.2.5p10, §6.4.4.2), their bytes read
-- through a union (§6.5.2.3p3); gcc and clang give the same value
def fltObj : String := "typedef double real; typedef float vec[3];
union bits { double d; unsigned long u; float f; unsigned v[2]; };
struct p { float x; double y; char c; };
static double st = 1.5, zero;
static float sa[3] = { 0.25f, 1e-45f };
static struct p sp[2] = { { 0.5f, 3.0, 7 }, { .y = 0x1p-1074 } };
static real pick(real a, real b, int c) { if (c) return a; return b; }
static float third(vec v) { return v[2]; }
static unsigned long enc(double d) { union bits b; b.d = d; return b.u; }
static struct p mk(float x) { struct p q = { x }; q.y = sp[0].y; return q; }
int main(void) {
  vec v = { 1.0f, 2.0f, 1e38f };
  double a, *q = &a; const double big = 1.7976931348623157e308;
  union bits b; struct p r; unsigned long s;
  a = st; s = enc(a) >> 48;
  *q = pick(0.1, big, 1); s = s * 31 + enc(a) % 65521;
  a = pick(0.1, big, 0); s = s * 31 + enc(a) % 65521;
  b.f = third(v); s = s * 31 + b.v[0] % 65521;
  b.f = sa[1]; s = s * 31 + b.v[0];
  r = mk(v[1] = 5e-1f); b.f = r.x; s = s * 31 + b.v[0] % 65521;
  s = s * 31 + enc((r = sp[1]).y) + enc(zero) + enc(r.y);
  s = s * 31 + enc(sp[0].y) % 65521 + (a = 2.5, r.c) + sizeof(float) * sizeof a;
  { struct { float w; } in = { 8.0f }; b.f = in.w; s = s * 31 + b.v[0] % 65521; }
  b.f = (float){ 3.0f }; s = s * 31 + b.v[0] % 65521;
  return s % 251;
}"
#guard lunitOf fltObj == some ["pick", "third", "enc", "mk", "main"]
#guard coreRun fltObj == some 176
-- §6.4.4.2p4: the types of the constants
#guard qty dm σp (.const (.float "1.5")) matches some (.rv (.float .double))
#guard qty dm σp (.const (.float "1.5f")) matches some (.rv (.float .float))
#guard (qrun dm σp (Mem.empty 64) (.const (.float "1.5f"))) matches .ok (.flt .float 0x3fc00000, _)
-- an object without a value: reading it is undefined (§6.3.2.1p2)
#guard coreRun "int main(void) { double d, e = 1.0; e = d; return e; }" == none
-- §6.7.9p10: an object with static storage duration is a positive zero
#guard coreRun "static double z; int main(void) { union { double d; unsigned long u; } b; b.d = z; return b.u == 0; }" == some 1
-- §6.5.4p4, §6.5.16.1p1: no conversion between pointers and floating types
#guard bothReject "int main(void) { double d = 1.0; int *p = (int *)d; return p == 0; }"
#guard bothReject "int main(void) { double d; int x; d = &x; return 0; }"
#guard bothReject "int main(void) { float f; double *p = &f; return p == 0; }"


/-! ### Floating types: operations and conversions -/

/-- The exit status of the program that the driver compiles, with the
functions for floating-point arithmetic. -/
def coreRunF (src : String) : Option Int :=
  match Id.run (safecc.Front.parseFile Target.rv64 (fun _ => (none : Option String)) "main.c"
      (src ++ "\n")) with
  | .ok tu => match Elab.elabProgram Target.rv64 [("main.c", tu)] with
    | .ok p => (runProgram Target.rv64 p).toOption
    | .error _ => none
  | .error _ => none

/-- Whether a source text is of the fragment, and its program exits with `v`. -/
def inRun (src : String) (v : Int) : Bool := (lunitOf src).isSome && coreRunF src == some v

/-- Whether a source text is not of the fragment, but its program exits with
`v`. -/
def outRun (src : String) (v : Int) : Bool := lunitOf src == none && coreRunF src == some v

/-- The storage of an implementation that needs none for its operations. -/
def noSt : FpStore := fun _ _ => some []

/-- The value of an expression of type `int`, by the surface semantics with
operations that leave no object behind, and by the program. -/
def fltBoth (e : String) : Option Int × Option Int :=
  let src := "int main(void) { return " ++ e ++ "; }"
  (mainRet src noSt, coreRunF src)

-- the values are those of gcc and of clang. An operand `(0, c)` is no
-- constant expression, so that the operation is one of the program
def fltVals : List (String × Int) := [
  ("(0, 1.5) + (0, 2.25) == 3.75", 1),
  ("(0, 0.1) + (0, 0.2) == (0, 0.3)", 0),
  ("(0, 0.1f) + (0, 0.2f) == (0, 0.3f)", 1),
  ("(0, 0.1f) == (0, 0.1)", 0),
  ("(0, 1.0) / (0, 3.0) * 3.0 == 1", 1),
  ("(int)((0, 7.0) / (0, 2)) * 10 + (int)((0, 7) / (0, 2.0f))", 33),
  ("(int)(-(0, 2.75)) * -10 + (int)(+(0, 3.99f))", 23),
  ("(int)(((0, 1e30f) * (0, 1e10f)) / (0, 1e30f) == (0, 1e10f))", 0),
  ("1 / (0, 0.0) > 1.7976931348623157e308", 1),
  ("(0, 0.0) == -(0, 0.0)", 1),
  ("1 / (0, 0.0) == 1 / -(0, 0.0)", 0),
  ("(0, 0.0) / (0, 0.0) == (0, 0.0) / (0, 0.0)", 0),
  ("(0, 0.0) / (0, 0.0) != (0, 1.0)", 1),
  ("((0, 0.0) / (0, 0.0) < 1.0) + ((0, 0.0) / (0, 0.0) >= 1.0) * 2 + ((0, 1.0) <= (0, 0.0) / (0, 0.0)) * 4", 0),
  ("!(0, 0.0) + !(0, 0.5) * 2 + !-(0, 0.0f) * 4 + !((0, 0.0) / (0, 0.0)) * 8", 5),
  ("((0, 0.0) || (0, 1e-300)) + ((0, 0.5f) && (0, -0.0)) * 2 + ((0, 1.0) && (0, 2)) * 4", 5),
  ("((0, 0.0) ? 1 : 2) + ((0, 0.5) ? 10 : 20) + ((0, 0.0) / (0, 0.0) ? 100 : 50)", 112),
  ("(int)((0, 1) ? (0, 2) : (0, 3.5)) + (int)(((0, 0) ? (0, 2) : (0, 3.5f)) * 2)", 9),
  ("(_Bool)(0, 0.25) + (_Bool)(0, -0.0) * 2 + (_Bool)((0, 0.0) / (0, 0.0)) * 4", 5),
  ("(int)(float)(0, 16777217) - 16777210", 6),
  ("(int)(double)(0, 16777217) - 16777210", 7),
  ("(0, 9007199254740993L) == (0, 9007199254740992.0)", 1),
  ("(0, 18446744073709551615UL) == (0, 18446744073709551616.0)", 1),
  ("(int)((unsigned long)(0, 9223372036854775808.0) >> 60)", 8),
  ("(int)(unsigned char)(0, 255.9) + (int)(unsigned)(0, -0.9)", 255),
  ("(int)(signed char)(0, -128.5) + 130", 2),
  ("(0, 2147483647.5) > (0, 2147483647)", 1),
  ("(int)(0, 2147483647.5) == 2147483647", 1),
  ("(0, (float)1e-46) == (0, 0)", 1),
  ("(0, 'a') * (0, 0.5f) == 48.5", 1),
  ("(0, 5u) - (0, 5.5) == (0, -.5)", 1),
  ("(int)sizeof((0, 1.0f) + (0, 1)) + (int)sizeof((0, 1.0f) * (0, 1.0)) * 10", 84),
  ("(0, 3.0f) < (0, 4) && (0, 4.0) > (0, 3.0f) && (0, 1) <= (0, 1.0)", 1),
  ("1.5 + 2.5f == 4 && 1 / 4.0 == .25 && (float)0.1 != 0.1 && -(2 * 3.5) == -7.0", 1)]
#guard fltVals.all fun (e, v) => fltBoth e == (some v, some v)
-- the same for `long double`; the values are those of gcc for aarch64, whose
-- `long double` is binary128 too
def ldVals : List (String × Int) := [
  ("(0, 1.0L) + (0, 2) == 3", 1),
  ("(0, 1.0L) / (0, 3) * 3 == 1", 1),
  ("(0, 1.0L) / (0, 3) == 1.0L / 3", 1),
  ("(0, 1.0L) / (0, 3) != 1.0 / 3", 1),
  ("(int)((0, 7.75L) - (0, 2.5f))", 5),
  ("(int)(0, -2.9L)", -2),
  ("(unsigned char)(0, 255.99L)", 255),
  ("(long long)(0, 9223372036854775807LL) == (long long)(long double)(0, 9223372036854775807LL)", 1),
  ("(long double)(0, 18446744073709551615ULL) == 18446744073709551615.0L", 1),
  ("(long double)(0, 9007199254740993LL) != (double)(0, 9007199254740993LL)", 1),
  ("(float)(0, 0.1L) == 0.1f", 1),
  ("(double)(0, 0.1L) == 0.1", 1),
  ("(0, 0.1L) != 0.1", 1),
  ("-(0, 1.5L) == -1.5L && !(0, 0.0L) && !!(0, 1e-4940L)", 1),
  ("(_Bool)(0, 1e-4940L) + !(0, -0.0L)", 2),
  ("(0, 1e4932L) * 10 > (0, 1e4932L) && (0, 1e4932L) * 10 == (0, 1e4932L) * 100", 1),
  ("(0, 0.0L) / (0, 0) != (0, 0.0L) / (0, 0)", 1),
  ("(0, 1) ? (int)(0, 2.0L) : 3", 2),
  ("((0, 0) ? 1 : (0, 2.5L)) * 2 == 5", 1),
  ("(0, 2.0L) < (0, 3) && (0, 3) >= (0, 3.0L) && (0, 2.0L) <= (0, 2.0f) && (0, 3.0L) > (0, 2.0)", 1),
  ("(int)sizeof(long double) + (int)_Alignof(long double) + (int)sizeof((0, 1.0L) + (0, 1.0))", 48),
  ("1.5L + 2.5f == 4 && 1 / 4.0L == .25", 1)]
#guard ldVals.all fun (e, v) => fltBoth e == (some v, some v)
-- without storage only constants are computed (§6.6p8)
#guard mainRet "int main(void) { return 1.5 + 2.5f == 4; }" == some 1
#guard mainRet "int main(void) { double d = 1.5; return d + 2.5f == 4; }" == none
#guard mainRet "int main(void) { int x = 3; double d = (1.5 + 'a') / -4; return x; }" == none
-- a constant of type `long double` needs storage when the program runs; in the
-- initializer of an object with static storage duration it needs none
-- (tests/Surface/long_double.c)
#guard mainRet "int main(void) { return 1.5L == 1.5; }" == none
#guard lunitOf "int main(void) { return 1.5 + 2.5f == 4; }" == some ["main"]
-- undefined: a value out of the range of the integer type (§6.3.1.4p1),
-- and so an infinity and a NaN
def fltUndef : List String := [
  "(int)(0, 2147483648.0)",
  "(unsigned char)(0, 256.0)",
  "(int)((0, 0.0) / (0, 0.0))",
  "(int)(0, 2147483648.0L)",
  "(unsigned long long)(0, 1e30L) == 0",
  "(unsigned)(0, -1.0) == 0",
  "(int)(1 / (0, 0.0f))",
  "(long)(0, 9223372036854775808.0) == 0"]
#guard fltUndef.all fun e => (fltBoth e).1 == none
#guard (qval dm { σp with fst := noSt } (Mem.empty 64) (cast (tn ["int"]) (.const (.float "3e9"))))
  matches .error (.ub .floatToInt)
-- constraints: `%`, shifts, the bitwise operators and `~` have integer
-- operands (§6.5.5p2, §6.5.7p2, §6.5.10p2, §6.5.3.3p1), an index is an
-- integer (§6.5.2.1p1), a pointer moves by an integer (§6.5.6p2) and is not
-- compared with a floating value (§6.5.9p2)
#guard ["5.0 % 2", "1 << 1.0", "1.0f >> 1", "1.0 & 1", "1 | 2.0", "1 ^ 2.0f", "~1.0", "\"ab\"[1.0]", "*(\"ab\" + 1.0)",
  "\"ab\" == 1.0", "1 ? 1.0 : \"ab\"", "!(\"ab\" - 1.0)"].all fun e => bothReject ("int main(void) { return " ++ e ++ "; }")
#guard bothReject "int main(void) { switch (1.0) { default: return 0; } }"

-- parameters, results, members, arrays, initializers and conditions of
-- floating types, with conversions (§6.5.2.2p7, §6.8.6.4p3, §6.7.9p11,
-- §6.8.4.1p2, §6.8.5p4); gcc and clang give the same value
def fltOps : String := "typedef double real; struct v { float x, y; }; static double acc[3];
static real sq(real x) { return x * x; }
static double root(double a) { double x = a > 1 ? a : 1, y = (x + a / x) / 2; while (y < x) { x = y; y = (x + a / x) / 2; } return x; }
static float half(int n) { return n / 2.0f; }
static int sgn(double d) { if (d) { if (d < 0) return -1; return 1; } return 0; }
static double poly(const float *c, int n, double x) { double r = 0; int i; for (i = n - 1; i >= 0; i--) r = r * x + c[i]; return r; }
static struct v add(struct v a, struct v b) { struct v r = { a.x + b.x, a.y - b.y }; return r; }
static _Bool nan(double d) { return d != d; }
int main(void) {
  float c[3] = { 1, 2.5, 'a' }; int n = 3, k; unsigned r = 0; double d = n, e; float f = 0.1; unsigned char uc; long l;
  struct v s = add((struct v){ 1, f }, (struct v){ .y = 3 });
  r = r * 7 + (int)(root(2) * 1000); r = r * 7 + (int)half(7); r = r * 7 + sgn(-half(n)) + sgn(-0.0) + sgn(1e-300);
  r = r * 7 + (int)poly(c, n, half(1)); r = r * 7 + (int)(s.x * 10 + s.y); acc[n - 1] = sq(d) + 1; k = acc[2]; r = r * 7 + k;
  uc = acc[2] * 25; l = -1e15; r = r * 7 + uc + (int)(l % 1000); e = 0; r = r * 7 + nan(e / e) + !nan(1 / e);
  for (d = 0; d < 1; d = d + f) n = n + 1;
  do { n = n + 1; e = e + 0.75; } while (e != 3);
  r = r * 7 + n; k = (e = 2.5, e) ; r = r * 7 + k; return r % 251; }"
#guard lunitOf fltOps == some ["sq", "root", "half", "sgn", "poly", "add", "nan", "main"]
#guard coreRunF fltOps == some 187
-- a static initializer that is an arithmetic constant expression (§6.6p8)
#guard lunitOf "static double d = -1 / 4.0 + 2, e = 3; static float f = 0.1; static int i = 2.9; int main(void) { return i; }" == some ["main"]
#guard coreRunF "static double d = -1 / 4.0 + 2, e = 3; static float f = 0.1; static int i = 2.9; int main(void) { return (d == 1.75) + (e == 3) * 2 + (f == 0.1f) * 4 + i * 8; }" == some 23

-- compound assignment with a floating operand (§6.5.16.2p3): to an object
-- of an integer type, computed in the floating type and converted
def fltAsgs : List (String × Int) := [
  ("(argc += 2.7, argc *= 2.6, argc -= 0.5f, argc)", 4),
  ("(argc += 1.0 / 3, argc += 0.9, argc)", 0),
  ("(int)3.7 + (int)(-2.5 * 2) + (unsigned char)200.9f / 100", 0)]
#guard fltAsgs.all fun (e, v) =>
  let src := "int main(int argc, char **argv) { return " ++ e ++ "; }"
  mainRet src noSt == some v && coreRunF src == some v
-- to an object `d` of the type `double`, 1.5 before, with the
-- implementation's own object
def md : Mem × Pointer × Pointer :=
  match (Mem.empty 64).alloc .object 8 8 false (Mem.encodeInt 8 0x3ff8000000000000) with
  | some (m, i) =>
    let pd : Pointer := ⟨.alloc i, (m.allocs.getD i default).base⟩
    match m.alloc .object 8 8 false (Mem.encodeInt 8 0) with
    | some (m, i) => (m, pd, ⟨.alloc i, (m.allocs.getD i default).base⟩)
    | none => (m, pd, default)
  | none => (Mem.empty 64, default, default)
def σd : PEnv := { ((σp.bind "d" (.obj (.float .double) {} md.2.1)).bind ".scratch"
  (.obj (.int .ullong) {} md.2.2)) with fst := noSt }
-- without that object in scope the assignment is outside the fragment
#guard (qty dm (σp.bind "d" (.obj (.float .double) {} md.2.1)) (.assign "+=" (.ident "d") (c 1))).isNone
/-- The encoding of the value of the expression and of `d` after it. -/
def dval (e : Ast.Expr) : Option (Nat × Nat) :=
  match qval dm σd md.1 e with
  | .ok (v, m, _) => match qval dm σd m (.ident "d") with
    | .ok (w, _, _) => some (v.toBits, w.toBits)
    | .error _ => none
  | .error _ => none
def fl (s : String) : Ast.Expr := .const (.float s)
#guard dval (.assign "+=" (.ident "d") (c 1)) == some (0x4004000000000000, 0x4004000000000000)
#guard dval (.assign "*=" (.ident "d") (fl "0.1f")) == some (0x3fc3333338000000, 0x3fc3333338000000)
#guard dval (.prefix false (.ident "d")) == some (0x4004000000000000, 0x4004000000000000)
#guard dval (.prefix true (.paren (.ident "d"))) == some (0x3fe0000000000000, 0x3fe0000000000000)
-- the operands are unsequenced (§6.5.16p3), as those of `d = d + (d = 1.0)`
#guard qval dm σd md.1 (.assign "+=" (.ident "d") (.assign "=" (.ident "d") (fl "1.0"))) matches .error .unseq
-- `%=` and the others take integers (§6.5.16.2p2)
#guard (qty dm σd (.assign "%=" (.ident "d") (c 1))).isNone
#guard bothReject "int main(void) { double d = 1; d %= 2; return 0; }"
#guard bothReject "int main(void) { int i = 1; i <<= 1.0; return 0; }"
#guard bothReject "int main(void) { const double d = 1; d += 2; return 0; }"
#guard lunitOf "int main(void) { double d = 1; d++; return 0; }" == some ["main"]
#guard coreRunF "int main(void) { double d[2] = { 1, 2 }; int i = 0; d[i++] += 1; d[1]--; return i * 10 + (int)(d[0] + d[1]); }" == some 13
def fltOps2 : String := "struct q { double v[3]; float w; int n; }; static double tot;
static double run(struct q *p, int k) { int i; for (i = 0; i < 3; ++i) { p->v[i] += k * 0.5; p->v[(i + 1) - 1] *= 1.5f; p[0].w -= p->v[i]; tot += p->w; } p->n /= 0.3; return p->v[k % 3]; }
int main(void) {
  struct q s = { { 1, 2.5, -3 }, 1.5f, 7 }; float m[2][2] = { { 0.1f, 2 }, { 3, 4 } }, *f = m[0]; double d = 10; int i = 5; unsigned char c = 200; unsigned r = 0; long l = 3;
  r = r * 31 + (unsigned)(long)(run(&s, 4) * 1000); r = r * 31 + (unsigned)(long)(s.w * 100) + s.n; r = r * 31 + (unsigned)(long)(tot * 100);
  m[i - 4][l % 2] /= 0.7; *f += i; f[1] -= *f; (*(f + 1)) *= 3; r = r * 31 + (int)(m[1][1] * 1e4f); r = r * 31 + (unsigned)(int)(m[0][1] * 100);
  i *= 1.7; c += 20.9f; l -= 7.5; r = r * 31 + i * c + (int)l; ++d; --m[0][0]; d -= 0.25; ++*f; r = r * 31 + (int)(d * 8) + (int)*f;
  d /= 3; r = r * 31 + (int)((d *= d) * 1e6); i += d += 1; r = r * 31 + i; return r % 251; }"
#guard lunitOf fltOps2 == some ["run", "main"]
#guard coreRunF fltOps2 == some 119
-- casts to integer types in constant expressions (§6.6p8)
def fltInit : String := "static int a = (int)2.9, b = (unsigned char)200.7f + (long)-1.5; static double d = (int)(7 / 2.0) / 2, e = (float)16777217; static float t[2] = { (short)1e4, (_Bool)0.1 };
int main(void) { return a + b % 64 + (d == 1) * 2 + (e == 16777216) + (t[0] == 10000) * 4 + (t[1] == 1) * 8; }"
#guard lunitOf fltInit == some ["main"]
#guard coreRunF fltInit == some 24

-- a compound assignment whose right operand calls a function that changes
-- the object: the object is read after the call (§6.5.16.2p3); gcc and
-- clang give the same values
def callAsgs : List (String × Int) := [
  ("static int x; static int g(void) { x = 10; return 1; } int main(void) { x = 1; x += g(); return x; }", 11),
  ("static unsigned char x; static int g(void) { x = 250; return 10; } int main(void) { x = 1; x += g(); return x; }", 4),
  ("static long long x; static int g(void) { x = 1LL << 40; return 1; } int main(void) { x = 1; x -= g(); return x == (1LL << 40) - 1; }", 1),
  ("static _Bool x; static int g(void) { x = 0; return 0; } int main(void) { x = 1; x += g(); return x; }", 0),
  ("static int a[4], *p; static int g(void) { p = a + 1; return 2; } int main(void) { p = a; p += g(); return p - a; }", 3),
  ("static int a[4]; static int g(void) { a[2] = 40; return 2; } int main(void) { a[2] = 1; a[2] += g(); return a[2]; }", 42),
  ("static struct { unsigned b : 5; } s; static int g(void) { s.b = 30; return 5; } int main(void) { s.b = 1; s.b += g(); return s.b; }", 3),
  ("static struct t { int k; int b : 7; } s, *q = &s; static int g(void) { q->b = -30; q->k = 50; return 4; } int main(void) { q->b = 1; q->b += g(); q->k = 1; q->k -= g(); return q->k - q->b; }", 76),
  ("int g(int *p) { *p = 40; return 2; } int main(void) { int x = 1; return x += g(&x); }", 42),
  ("static int x; static int g(void) { x = 10; return 1; } int main(void) { int r; x = 1; r = x++; return r * 10 + (x += (g(), 2)); }", 22)]
#guard callAsgs.all fun (src, v) => (lunitOf src).isSome && coreRunF src == some v
-- the surface semantics gives 11 too, with functions that return 1 and
-- change `a[0]` to 10, `p` to `a`, and `d` to 10.0
def σg (σ : PEnv) (q : Pointer) (bs : List MemByte) : PEnv :=
  { σ with
    ids := fun y => if y == "chg" then some (.fn "chg" (.int .int) [] false) else σ.ids y
    call := fun _ _ m => match m.storeBytes q bs bs.length with
      | .ok m => .ok (some (.int 1), m)
      | .error u => .error (.ub u) }
/-- The value of the assignment and of its left operand after it. -/
def gval (σ : PEnv) (m : Mem) (op : String) (l : Ast.Expr) : Option (SV × SV) :=
  match qval dm σ m (.assign op l (call "chg" [])) with
  | .ok (v, m, _) => (qval dm σ m l).toOption.map fun x => (v, x.1)
  | .error _ => none
#guard gval (σg σp arr.2.1 (Mem.encodeInt 4 10)) sm.1 "+=" (idx a (c 0)) matches some (.int 11, .int 11)
#guard gval (σg σp arr.2.1 (Mem.encodeInt 4 10)) sm.1 "-=" (idx a (c 0)) matches some (.int 9, .int 9)
#guard match gval (σg σp arr.2.2 (Mem.encodePtr 8 arr.2.1)) sm.1 "+=" p with
  | some (.ptr q, .ptr q') => q.addr == pbase + 4 && q == q'
  | _ => false
#guard gval (σg σd md.2.1 (Mem.encodeInt 8 0x4024000000000000)) md.1 "+=" (.ident "d")
  matches some (.flt .double 0x4026000000000000, .flt .double 0x4026000000000000)
-- `g.a` and `pg->a`, 5 before, changed to 2
#guard gval (σg σB bm.2.1 (Mem.encodeInt 1 106)) bm.1 "+=" (mem g' "a") matches some (.int 3, .int 3)
#guard gval (σg σB bm.2.1 (Mem.encodeInt 1 106)) bm.1 "-=" (.member pg' true "a") matches some (.int 1, .int 1)
-- the read is not sequenced after a modification by the operand itself
#guard gval (σg σp arr.2.1 (Mem.encodeInt 4 10)) sm.1 "+=" (idx a (.postfix false (idx a (c 0)))) matches none
#guard qval dm (σg σp arr.2.1 (Mem.encodeInt 4 10)) sm.1 (.assign "+=" (idx a (c 0))
  (bin .add (call "chg" []) (asn (idx a (c 0)) (c 1)))) matches .error .unseq
-- the object of a compound assignment is determined once, also where the
-- call changes what the left operand designates (§6.5.16.2p3): `d1` is 5.0,
-- `d2` is 20.0, `pd` points to `d1`, and the call makes it point to `d2`
def m2 : Mem × Pointer × Pointer × Pointer × Pointer :=
  match (Mem.empty 64).alloc .object 16 8 false (Mem.encodeInt 8 0x4014000000000000 ++ Mem.encodeInt 8 0x4034000000000000) with
  | some (m, i) =>
    let p1 : Pointer := ⟨.alloc i, (m.allocs.getD i default).base⟩
    let p2 : Pointer := { p1 with addr := p1.addr + 8 }
    match m.alloc .object 8 8 false (Mem.encodePtr 8 p1) with
    | some (m, i) =>
      let pp : Pointer := ⟨.alloc i, (m.allocs.getD i default).base⟩
      match m.alloc .object 8 8 false (Mem.encodeInt 8 0) with
      | some (m, i) => (m, p1, p2, pp, ⟨.alloc i, (m.allocs.getD i default).base⟩)
      | none => (m, p1, p2, pp, default)
    | none => (m, p1, p2, default, default)
  | none => (Mem.empty 64, default, default, default, default)
def σ2 : PEnv := σg { ((((σp.bind "d1" (.obj (.float .double) {} m2.2.1)).bind "d2"
  (.obj (.float .double) {} m2.2.2.1)).bind "pd" (.obj (.pointer {} (.float .double)) {} m2.2.2.2.1)).bind
  ".scratch" (.obj (.int .ullong) {} m2.2.2.2.2)) with fst := noSt } m2.2.2.2.1 (Mem.encodePtr 8 m2.2.2.1)
/-- The encodings of the value of `*pd += chg()`, `d1` and `d2` after it:
exactly one of the two is changed by 1.0. -/
def once : Option (Nat × Nat × Nat) :=
  match qval dm σ2 m2.1 (.assign "+=" (deref (.ident "pd")) (call "chg" [])) with
  | .ok (v, m, _) => match qval dm σ2 m (.ident "d1"), qval dm σ2 m (.ident "d2") with
    | .ok (x, _, _), .ok (y, _, _) => some (v.toBits, x.toBits, y.toBits)
    | _, _ => none
  | .error _ => none
#guard once == some (0x4035000000000000, 0x4014000000000000, 0x4035000000000000) ||
  once == some (0x4018000000000000, 0x4018000000000000, 0x4034000000000000)
-- `E1` and the read of the object are unsequenced with `E2` (§6.5p2): `E2`
-- modifies the pointer that `E1` reads, or the object
#guard qval dm σ2 m2.1 (.assign "+=" (deref (.ident "pd")) (.unary "*" (.postfix false (.ident "pd"))))
  matches .error .unseq
#guard qval dm σ2 m2.1 (.assign "+=" (deref (.ident "pd")) (.assign "=" (.ident "d1") (c 1))) matches .error .unseq
def onceAsgs : List String := [
  "static int i; static float a[4]; static float h(void) { i = 2; return 1.0f; }
    int main(void) { a[1] = 5; a[2] = 20; i = 1; a[i] += h(); return a[1] * 100 + a[2]; }",
  "static int i; static double a[4]; static double h(void) { i = 2; return 1; }
    int main(void) { a[1] = 5; a[2] = 20; i = 1; a[i] += h(); return a[1] * 100 + a[2]; }",
  "static int i; static int a[4]; static double h(void) { i = 2; return 1; }
    int main(void) { a[1] = 5; a[2] = 20; i = 1; a[i] += h(); return a[1] * 100 + a[2]; }",
  "static int i; static long long a[4]; static float h(void) { i = 2; return 1; }
    int main(void) { a[1] = 5; a[2] = 20; i = 1; a[i] += h(); return a[1] * 100 + a[2]; }",
  "static struct s { int b : 7; float f; } a[4], *p; static float h(void) { p = &a[2]; return 1; }
    int main(void) { a[1].f = 5; a[2].f = 20; p = &a[1]; p->f += h(); return a[1].f * 100 + a[2].f; }"]
#guard onceAsgs.all fun src => lunitOf src == some ["h", "main"] &&
  (coreRunF src == some 620 || coreRunF src == some 521)
def fltCallAsgs : List (String × Int) := [
  ("static double x; static double g(void) { x = 10; return 1; } int main(void) { x = 1; x += g(); return x; }", 11),
  ("static float x; static int g(void) { x = 10; return 4; } int main(void) { x = 1; x /= g(); return x * 10; }", 25),
  ("static int x; static double g(void) { x = 10; return 2.5; } int main(void) { x = 1; x -= g(); return x; }", 7)]
#guard fltCallAsgs.all fun (src, v) => lunitOf src == some ["g", "main"] && coreRunF src == some v
-- but the read and a modification by the operand itself stay unsequenced
-- (§6.5p2)
def unseqAsgs : List String := [
  "int main(int x, char **v) { return x += (x = 2); }",
  "int main(int x, char **v) { return x += (x = 2, 3); }",
  "int main(int x, char **v) { return x += x++; }"]
#guard unseqAsgs.all fun src => (lunitOf src).isSome && mainRet src == none

/-! ## Volatile objects (§6.7.3p7, §5.1.2.3p2)

Each access to a volatile object is an event of the memory (`Mem.events`):
whether it is a store, the address, the size and the value. The tests
compare the events themselves: each access once, in the order of the
implementation, which is one of those the standard allows (§6.5p3). The
objects are numbered in the order of their first access. -/

/-- The events of an execution, the oldest first, with the address of
each as the number of the object among those accessed before. -/
def numbered (evs : List Event) : List (Bool × Nat × Nat × Int) :=
  let as := evs.map fun e => match e with | .vread a _ _ | .vwrite a _ _ => a
  let nums := as.foldl (fun l a => if l.contains a then l else l ++ [a]) []
  evs.map fun e => match e with
    | .vread a n v => (false, nums.idxOf a, n, v)
    | .vwrite a n v => (true, nums.idxOf a, n, v)

/-- A read of the object `o` of size `n` with the value `v`. -/
def rdE (o n : Nat) (v : Int) : Bool × Nat × Nat × Int := (false, o, n, v)
/-- A store in the object `o` of size `n` of the value `v`. -/
def wrE (o n : Nat) (v : Int) : Bool × Nat × Nat × Int := (true, o, n, v)

/-- The events `tr` on a target of 32 bits: an access of 8 bytes is two of 4, the lower address first
(`Interp.accessEvents`, §6.7.3p7), and the objects of these are numbered in the order of the first access too. -/
def halves (tr : List (Bool × Nat × Nat × Int)) : List (Bool × Nat × Nat × Int) :=
  let l := tr.flatMap fun (w, o, n, v) =>
    if n = 8 then [(w, 2 * o, 4, v % 2 ^ 32), (w, 2 * o + 1, 4, v / 2 ^ 32 % 2 ^ 32)] else [(w, 2 * o, n, v)]
  let nums := l.foldl (fun l e => if l.contains e.2.1 then l else l ++ [e.2.1]) []
  l.map fun (w, o, n, v) => (w, nums.idxOf o, n, v)

/-- The exit status and the events of the program for `t` that the
elaborator makes of a source text. -/
def coreTrace (t : Target) (src : String) : Option (Int × List (Bool × Nat × Nat × Int)) :=
  match Id.run (safecc.Front.parseFile t (fun _ => (none : Option String)) "main.c" (src ++ "\n")) with
  | .ok tu => match Elab.elabProgram t [("main.c", tu)] with
    | .ok p => ((runTrace t p).toOption).map fun r => (r.1, numbered r.2)
    | .error _ => none
  | .error _ => none

/-- The value and the events of `return e;`, the only statement of `main`,
by the surface semantics, where the objects `objs`, each with the bytes
it holds, are those of the program, and a call returns its first
argument. With another function `g`, its parameters are those of the
objects that have their names (§6.9.1p9). -/
def surfTrace (objs : List (String × List Nat)) (src : String) (g : String := "main") :
    Option (Int × List (Bool × Nat × Nat × Int)) :=
  let (m, ps) := objs.foldl (fun (m, ps) (x, bs) =>
    match m.alloc .object bs.length 8 false (bs.map fun b => .byte (UInt8.ofNat b) .empty) with
    | some (m, i) => (m, ps ++ [(x, (⟨.alloc i, (m.allocs.getD i default).base⟩ : Pointer))])
    | none => (m, ps)) (Mem.empty 64, ([] : List (String × Pointer)))
  match (lunitIn (fun x => (ps.lookup x).getD default) src).bind fun r =>
      (r.1.lookup g).map ((LProg.ofList r.1 0).sigs, ·) with
  | some (sigs, f) =>
    match ownDecls f.body with
    | (own, [.stmt _ (.return (some e))]) =>
      let (m, σ) := withOwn own m (f.env sigs (fun _ vs m => .ok (vs.head?, m))
        (f.params.map fun xt => (ps.lookup xt.1).getD default) fun _ _ => none)
      match qval dm σ m e with
      | .ok (v, m', _) => some ((retConv dm f.ret v).toInt, numbered m'.events.reverse)
      | .error _ => none
    | _ => none
  | none => none
def volTraces : List (String × Int × List (Bool × Nat × Nat × Int)) := [
  -- a read and a store; the value stored is the converted one (§6.5.16.1p2)
  ("static volatile int v = 5; static volatile unsigned char w; int main(void) { w = 300; v = w +
    v; return v; }",
    49, [wrE 0 1 44, rdE 0 1 44, rdE 1 4 5, wrE 1 4 49, rdE 1 4 49]),
  -- `op=` reads the object once and stores it once (§6.5.16.2p3)
  ("static volatile unsigned char v = 250; int main(void) { v += 10; v <<= 2; v |= 1; return v; }",
    17, [rdE 0 1 250, wrE 0 1 4, rdE 0 1 4, wrE 0 1 16, rdE 0 1 16, wrE 0 1 17, rdE 0 1 17]),
  -- `++` and `--`, as prefix and as postfix, read once and store once (§6.5.2.4p2, §6.5.3.1p2)
  ("static volatile short v = 7; int main(void) { int a = v++, b = ++v, c = v--, d = --v; return
    a * 1000 + b * 100 + c * 10 + d; }",
    7997, [rdE 0 2 7, wrE 0 2 8, rdE 0 2 8, wrE 0 2 9, rdE 0 2 9, wrE 0 2 8, rdE 0 2 8, wrE 0 2 7]),
  -- one object to another
  ("static volatile int v = 1, w = 2; int main(void) { v = w; return v; }",
    2, [rdE 0 4 2, wrE 1 4 2, rdE 1 4 2]),
  -- `E1` is evaluated once: here after `E2`, whose call changes what it designates
  ("static int i; static volatile int a[3] = {10, 20, 30}; static int f(void) { i++; return i; }
    int main(void) { a[i] += f(); return a[0] * 100 + a[1]; }",
    1021, [rdE 0 4 20, wrE 0 4 21, rdE 1 4 10, rdE 0 4 21]),
  -- a read whose value is not used (§5.1.2.3p2, §6.8.3p2, §6.5.17p2)
  ("static volatile int v = 3; int main(void) { v; (void)v; v, 1; return 0; }",
    0, [rdE 0 4 3, rdE 0 4 3, rdE 0 4 3]),
  -- controlling expressions (§6.8.4.1p2, §6.8.5p4): a read each time
  ("static volatile int v = 2, w; int main(void) { int n = 0; if (v) n++; while (v) v -= 1; do
    n++; while (w); for (; w < 2; w++) n++; return n; }",
    4, [rdE 0 4 2, rdE 0 4 2, rdE 0 4 2, wrE 0 4 1, rdE 0 4 1, rdE 0 4 1, wrE 0 4 0, rdE 0 4 0,
      rdE 1 4 0, rdE 1 4 0, rdE 1 4 0, wrE 1 4 1, rdE 1 4 1, rdE 1 4 1, wrE 1 4 2, rdE 1 4 2]),
  -- the operand of `sizeof` is not evaluated (§6.5.3.4p2), and `&v` is no access
  ("static volatile int v = 3; static volatile int a[4]; int main(void) { volatile int *p = &v;
    volatile int *q = &a[1]; return sizeof v + sizeof a + sizeof(v++) + (p == &v) + (q == a + 1);
    }",
    26, []),
  -- a volatile member of a structure that is not volatile (§6.7.3p5)
  ("struct s { int x; volatile unsigned short y; }; static struct s a = {1, 2}; int main(void) {
    struct s *p = &a; a.x = 5; a.y = a.x; p->y ^= 3; p->x = p->y; return a.x; }",
    6, [wrE 0 2 5, rdE 0 2 5, wrE 0 2 6, rdE 0 2 6]),
  -- the members of a volatile structure (§6.7.3p9, §6.5.2.3p3)
  ("struct s { int x; short y; }; static volatile struct s a = {1, 2}; int main(void) { volatile
    struct s *p = &a; p->x = p->y; a.y++; return p->x + a.y; }",
    5, [rdE 0 2 2, wrE 1 4 2, rdE 0 2 2, wrE 0 2 3, rdE 1 4 2, rdE 0 2 3]),
  -- `&&`, `||`, `?:` and the comma operator: only the operands evaluated
  ("static volatile int v = 0, w = 1; int main(void) { int r = v && w; r += w || v; r += v ? v :
    w; return r * 10 + (v, w); }",
    21, [rdE 0 4 0, rdE 1 4 1, rdE 0 4 0, rdE 1 4 1, rdE 0 4 0, rdE 1 4 1]),
  -- arguments (§6.5.2.2p10)
  ("static volatile int v = 4, w = 1; static int g(int a, int b) { return a - b; } int main(void)
    { return g(v, w); }",
    3, [rdE 0 4 4, rdE 1 4 1]),
  -- `return v;`
  ("static volatile int v = 4; static int g(void) { return v; } int main(void) { return g(); }",
    4, [rdE 0 4 4]),
  -- an automatic object, whose initialization is a store, and a `static` one, which is initialized before the program starts (§5.1.2p1)
  ("int main(void) { volatile int v = 3; volatile unsigned char c; c = v; { static volatile int s
    = 9; s += c; return s; } }",
    12, [wrE 0 4 3, rdE 0 4 3, wrE 1 1 3, rdE 1 1 3, rdE 2 4 9, wrE 2 4 12, rdE 2 4 12]),
  -- accesses through a pointer to a volatile type (§6.7.3p6)
  ("static int buf[2]; int main(void) { volatile unsigned *p = (volatile unsigned *)buf; p[1] =
    0x100; *p = p[1] >> 4; return *(volatile unsigned char *)p + buf[1]; }",
    272, [wrE 0 4 256, rdE 0 4 256, wrE 1 4 16, rdE 1 1 16]),
  -- `_Bool` (§6.3.1.2p1)
  ("static volatile _Bool b; int main(void) { b = 7; b ^= 1; ++b; return b; }",
    1, [wrE 0 1 1, rdE 0 1 1, wrE 0 1 0, rdE 0 1 0, wrE 0 1 1, rdE 0 1 1]),
  -- a volatile operand of a compound assignment to a volatile object
  ("static volatile int v = 6, w = 3; int main(void) { v -= w; v += w++; return v * 10 + w; }",
    64, [rdE 0 4 3, rdE 1 4 6, wrE 1 4 3, rdE 0 4 3, wrE 0 4 4, rdE 1 4 3, wrE 1 4 6, rdE 1 4 6,
      rdE 0 4 4]),
  -- the object in the value stored in it: the read is sequenced before the store (§6.5.16p3)
  ("static volatile int v = 6; int main(void) { v = v + 1; v = v | 1; return v; }",
    7, [rdE 0 4 6, wrE 0 4 7, rdE 0 4 7, wrE 0 4 7, rdE 0 4 7]),
  -- the value of an assignment is the one stored, and the object is not read for it (§6.5.16p3, footnote)
  ("static volatile unsigned char v; int main(void) { int a = v = 257; int b = (v += 3); return a
    * 10 + b; }",
    14, [wrE 0 1 1, rdE 0 1 1, wrE 0 1 4]),
  -- registers in the style of a vendor header
  ("typedef struct { volatile unsigned MODER; volatile unsigned AFR[2]; } GPIO; static unsigned
    blk[3]; int main(void) { GPIO *g = (GPIO *)blk; unsigned pin = 9; g->MODER = (g->MODER & ~(3u
    << 2)) | (1u << 2); g->AFR[pin >> 3] |= 5; return g->MODER + g->AFR[1]; }",
    9, [rdE 0 4 0, wrE 0 4 4, rdE 1 4 0, wrE 1 4 5, rdE 0 4 4, rdE 1 4 5]),
  -- an lvalue with a call
  ("static volatile int a[2] = {1, 2}; static int n; static volatile int *f(void) { n++; return
    &a[1]; } int main(void) { *f() = 5; return *f() * 10 + n; }",
    52, [wrE 0 4 5, rdE 0 4 5]),
  -- `E1` with a volatile access is evaluated once, before a call in `E2`, and the
  -- object is read after it (§6.5.16.2p3)
  ("static volatile int i = 1, a[2] = {3, 4}; static int f(void) { a[0]++; return i; } int main(void)
    { a[i] += 2; a[i] -= f(); return a[1]--; }",
    5, [rdE 0 4 1, rdE 1 4 4, wrE 1 4 6, rdE 0 4 1, rdE 2 4 3, wrE 2 4 4, rdE 0 4 1, rdE 1 4 6, wrE 1 4 5,
      rdE 1 4 5, wrE 1 4 4]),
  -- the same with a step in `E1`, and in the lvalue of `++`
  ("static volatile int a[2] = {3, 4}; int main(void) { int i = 0; a[i++] *= a[1]; return --a[i] + i; }",
    4, [rdE 0 4 4, rdE 1 4 3, wrE 1 4 12, rdE 0 4 4, wrE 0 4 3]),
  -- a counter that is waited for
  ("static volatile unsigned t; int main(void) { while (++t < 3) ; return t++ > 2; }",
    1, [rdE 0 4 0, wrE 0 4 1, rdE 0 4 1, wrE 0 4 2, rdE 0 4 2, wrE 0 4 3, rdE 0 4 3, wrE 0 4 4]),
  -- the controlling expression of a `switch` (§6.8.4.2p5)
  ("static volatile int v = 2; int main(void) { switch (v) { case 2: return 7; default: return 1;
    } }",
    7, [rdE 0 4 2])]
#guard volTraces.all fun (src, r, tr) => (lunitOf src).isSome &&
  coreTrace .rv64 src == some (r, tr) && coreTrace .rv32 src == some (r, halves tr)

/-- Expressions over `volatile int v`, `volatile unsigned char w` and `int x`,
which are 5, 200 and 7, each with its value and its events by the
surface semantics; the program has the same (`elab_peff`). -/
def volExprs : List (String × Int × List (Bool × Nat × Nat × Int)) := [
  ("v", 5, [rdE 0 4 5]),
  ("(v)", 5, [rdE 0 4 5]),
  ("w + v", 205, [rdE 0 1 200, rdE 1 4 5]),
  ("v = w", 200, [rdE 0 1 200, wrE 1 4 200]),
  ("w = 300", 44, [wrE 0 1 44]),
  ("v = v + 1", 6, [rdE 0 4 5, wrE 0 4 6]),
  ("v = (v, v)", 5, [rdE 0 4 5, rdE 0 4 5, wrE 0 4 5]),
  ("x = v", 5, [rdE 0 4 5]),
  ("v += 3", 8, [rdE 0 4 5, wrE 0 4 8]),
  ("v -= w", -195, [rdE 0 1 200, rdE 1 4 5, wrE 1 4 (-195)]),
  ("w += v", 205, [rdE 0 4 5, rdE 1 1 200, wrE 1 1 205]),
  ("w <<= 1", 144, [rdE 0 1 200, wrE 0 1 144]),
  ("v++", 5, [rdE 0 4 5, wrE 0 4 6]),
  ("--v", 4, [rdE 0 4 5, wrE 0 4 4]),
  ("w-- + 1000", 1200, [rdE 0 1 200, wrE 0 1 199]),
  ("v += x++", 12, [rdE 0 4 5, wrE 0 4 12]),
  ("*&v", 5, [rdE 0 4 5]),
  ("*(&v + 0) |= 2", 7, [rdE 0 4 5, wrE 0 4 7]),
  ("(&v)[0]", 5, [rdE 0 4 5]),
  ("(volatile int *)&x == &x", 1, []),
  ("*(volatile int *)&x", 7, [rdE 0 4 7]),
  ("(v, 1)", 1, [rdE 0 4 5]),
  ("((void)v, 1)", 1, [rdE 0 4 5]),
  ("((void)&v, 1)", 1, []),
  ("(int)sizeof v", 4, []),
  ("(int)sizeof(v = 1)", 4, []),
  ("&v == &v", 1, []),
  ("!v", 0, [rdE 0 4 5]),
  ("-v", -5, [rdE 0 4 5]),
  ("v && w", 1, [rdE 0 4 5, rdE 1 1 200]),
  ("!v && w", 0, [rdE 0 4 5]),
  ("v || w", 1, [rdE 0 4 5]),
  ("v ? w : x", 200, [rdE 0 4 5, rdE 1 1 200]),
  ("x ? x : v", 7, []),
  ("x + (x, v)", 12, [rdE 0 4 5])]
#guard volExprs.all fun (e, r, tr) =>
  let objs := "volatile int v = 5; volatile unsigned char w = 200; int x = 7; int main(void) { return "
  surfTrace [("v", [5, 0, 0, 0]), ("w", [200]), ("x", [7, 0, 0, 0])] (objs ++ e ++ "; }") == some (r, tr) &&
  coreTrace .rv64 (objs ++ e ++ "; }") == some (r, tr) && coreTrace .rv32 (objs ++ e ++ "; }") == some (r, halves tr)

-- a read of a volatile object is a side effect on it (§5.1.2.3p2), so two
-- accesses to one that no sequence point separates are undefined (§6.5p2),
-- also two reads, where at least one is not the operand of the other
def volUnseq : List String := ["v + v", "v = v++", "v += v", "v + (v = 1)", "v * 0 + v", "v++ + v",
  "*&v - v", "(v, 1) + v", "x + (x = v)", "v = (x = v, x) + v"]
#guard volUnseq.all fun e =>
  let src := "volatile int v = 5; int x = 7; int main(void) { return " ++ e ++ "; }"
  (lunitOf src).isSome && surfTrace [("v", [5, 0, 0, 0]), ("x", [7, 0, 0, 0])] src == none
-- also the arguments of a call (§6.5.2.2p10)
#guard ["v, v", "v, w", "v, v = w", "v, w = 3"].map (fun as =>
  let src := "volatile int v = 5, w = 6; int g(int a, int b) { return a; } int main(void) { return g(" ++ as ++ "); }"
  ((lunitOf src).isSome, surfTrace [("v", [5, 0, 0, 0]), ("w", [6, 0, 0, 0])] src)) == [
  (true, none), (true, some (5, [rdE 0 4 5, rdE 1 4 6])), (true, none), (true, some (5, [rdE 0 4 5, wrE 1 4 3]))]

-- volatile parameters: the same expressions with `v` and `w` as parameters have the same
-- accesses (§6.9.1p9, §6.7.3p7), and as parameters that are not volatile they have
-- none, except through a pointer to a volatile type
#guard volExprs.all fun (e, r, tr) =>
  let f (q : String) := s!"static int f({q}int v, {q}unsigned char w, int x) \{ return {e}; } int main(void) \{ return f(5, 200, 7); }"
  let objs := [("v", [5, 0, 0, 0]), ("w", [200]), ("x", [7, 0, 0, 0])]
  surfTrace objs (f "volatile ") "f" == some (r, tr) &&
    (surfTrace objs (f "") "f").map (·.2.isEmpty) == some (tr.isEmpty || !e.contains "volatile") &&
    coreTrace .rv64 (f "volatile ") == some (r, tr) && coreTrace .rv32 (f "volatile ") == some (r, halves tr)

-- volatile pointers: read, stored, and initialized while the program runs, with one
-- access each (§5.1.2.3p6, §6.7.3p7). The event has the address that the pointer has,
-- which the test leaves out
def volPtrs : List (String × Int × List (Bool × Nat)) := [
  ("static int x = 5, y = 6; static int *volatile p = &x; int main(void) { int a = *p; p = &y; return a * 10 + *p; }",
    56, [(false, 0), (true, 0), (false, 0)]),
  ("struct s { int v; struct s *volatile n; }; static struct s a = {1}, b = {2}; int main(void) { a.n = &b; b.n = 0;
    return a.n->v * 10 + (b.n == 0); }", 21, [(true, 0), (true, 1), (false, 0), (false, 1)]),
  ("typedef int *ip; static int x = 7; int main(void) { volatile ip p = &x; return p ? *p : 0; }",
    7, [(true, 0), (false, 0), (false, 0)]),
  ("static int f(int a) { return a + 1; } static int (*volatile fp)(int) = f; int main(void) {
    return fp(3) + (*fp)(4); }", 9, [(false, 0), (false, 0)]),
  ("struct s { int a : 3, b : 4; }; static struct s g = {1, 5}; static struct s *volatile p = &g; int main(void) {
    p->b = 6; p->b += 1; return p->b; }", 7, [(false, 0), (false, 0), (false, 0)]),
  ("static int a[3] = {1, 2, 3}; static int *volatile p = a; int main(void) { p[1] = 9; return p[1] + *(p + 2); }",
    12, [(false, 0), (false, 0), (false, 0)]),
  ("static int x = 3; static int *volatile p = &x, *volatile q; int main(void) { q = p; return *q; }",
    3, [(false, 0), (true, 1), (false, 1)]),
  -- the value of an assignment is the one stored, which is not read back (§6.5.16p3)
  ("static int x = 3; static int *volatile p; int main(void) { return *(p = &x); }", 3, [(true, 0)]),
  -- a pointer to a volatile pointer, and a volatile pointer to a volatile object
  ("static volatile int x = 3; static volatile int *volatile p = &x; int main(void) { volatile int *volatile *q = &p;
    **q = 4; return *p; }", 4, [(false, 0), (true, 1), (false, 0), (false, 1)])]
#guard volPtrs.all fun (src, r, tr) => (lunitOf src).isSome && [Target.rv64, .rv32].all fun t =>
  ((coreTrace t src).map fun x => (x.1, x.2.map fun e => (e.1, e.2.1))) == some (r, tr)
/-- As `volExprs`, over `int *volatile p`, the null pointer. -/
def volPtrExprs : List (String × Int × List (Bool × Nat × Nat × Int)) := [
  ("p == 0", 1, [rdE 0 8 0]), ("!p", 1, [rdE 0 8 0]), ("(p = 0, 3)", 3, [wrE 0 8 0]),
  ("(p = p) == 0", 1, [rdE 0 8 0, wrE 0 8 0]), ("p && x", 0, [rdE 0 8 0]), ("(int)sizeof *p", 4, []),
  ("&p == &p", 1, [])]
#guard volPtrExprs.all fun (e, r, tr) =>
  let src := "int *volatile p; int x = 7; int main(void) { return " ++ e ++ "; }"
  surfTrace [("p", List.replicate 8 0), ("x", [7, 0, 0, 0])] src == some (r, tr) && coreTrace .rv64 src == some (r, tr)
-- two accesses that no sequence point separates are undefined (§6.5p2)
#guard ["p == p", "p == (p = 0)", "(p = 0) == (p = 0)"].all fun e =>
  let src := "int *volatile p; int x = 7; int main(void) { return " ++ e ++ "; }"
  (lunitOf src).isSome && surfTrace [("p", List.replicate 8 0), ("x", [7, 0, 0, 0])] src == none

-- volatile arrays, structures and unions that are initialized while the program runs: one store of
-- each scalar (§6.7.9, §6.7.3p7), the zeros of those that the list leaves out first (§6.7.9p21)
def volInits : List (String × Int × List (Bool × Nat × Nat × Int)) := [
  ("int main(void) { volatile int a[2] = {1, 2}; return a[0]; }", 1, [wrE 0 4 1, wrE 1 4 2, rdE 0 4 1]),
  ("int main(void) { volatile short a[3] = {[1] = 7}; return a[2]; }",
    0, [wrE 0 2 0, wrE 1 2 0, wrE 2 2 7, rdE 1 2 0]),
  -- the members of a volatile structure, and what is not volatile beside it
  ("struct s { int x; unsigned char y; }; int main(void) { volatile struct s a = {300, 300}; struct s b = {1, 2};
    return a.y + b.y; }", 46, [wrE 0 4 300, wrE 1 1 44, rdE 1 1 44]),
  -- a string literal (§6.7.9p14), an array of unknown size
  ("int main(void) { volatile char s[] = \"ab\"; return s[1]; }", 98, [wrE 0 1 97, wrE 1 1 98, wrE 2 1 0, rdE 1 1 98]),
  -- the expressions of a list may read volatile objects, each before its store (§6.7.9p23)
  ("static volatile int v = 3; int main(void) { volatile int a[2] = {v, v}; return a[1]; }",
    3, [rdE 0 4 3, wrE 1 4 3, rdE 0 4 3, wrE 2 4 3, rdE 2 4 3]),
  -- a later initializer for the same scalar overrides an earlier one (§6.7.9p19), which is evaluated
  -- and stored too, as footnote 151 allows
  ("int main(void) { volatile int a[1] = {1, [0] = 2}; return a[0]; }", 2, [wrE 0 4 1, wrE 0 4 2, rdE 0 4 2]),
  -- a union is initialized through one member (§6.7.9p17)
  ("union u { short a; int b; }; int main(void) { volatile union u x = {.b = 5}; return x.b; }", 5, [wrE 0 4 5, rdE 0 4 5]),
  -- floating types and 64 bits
  ("int main(void) { volatile double d[2] = {1}; volatile long long q[1] = {-1}; return q[0] + 1; }",
    0, [wrE 0 8 0, wrE 1 8 0x3ff0000000000000, wrE 2 8 (-1), rdE 2 8 (-1)]),
  -- a structure as a whole gets its bytes, which is no access (§6.7.9p13)
  ("struct s { int x; }; static struct s g = {4}; int main(void) { volatile struct s a = g; return a.x; }", 4, [rdE 0 4 4]),
  -- a bit-field that the list leaves out: the bytes that hold it are stored, each by an access
  ("struct s { int x; int b : 3; }; int main(void) { volatile struct s a = {1}; return a.x; }",
    1, [wrE 0 1 0, wrE 1 1 0, wrE 2 1 0, wrE 3 1 0, wrE 4 4 1, rdE 4 4 1])]
#guard volInits.all fun (src, r, tr) => (lunitOf src).isSome &&
  coreTrace .rv64 src == some (r, tr) && coreTrace .rv32 src == some (r, halves tr)

-- qualifiers before the definition of a structure or union type are of the type of what is
-- declared (§6.7.3p5), at file scope, after `typedef` and `static`, and of a member
def volDefs : List String := [
  "volatile struct { int x; } v; int main(void) { return v.x; }",
  "static volatile struct s { int x; } v; int main(void) { return v.x; }",
  "const volatile union { int x; char c; } v; int main(void) { return v.x; }",
  "typedef volatile struct { int x; } T; T v; int main(void) { return v.x; }",
  "typedef volatile const struct s { int x; } T; T v; int main(void) { return v.x; }",
  "struct o { volatile struct { int x; } in; } v; int main(void) { return v.in.x; }"]
#guard volDefs.all fun src => surfTrace [("v", [7, 0, 0, 0])] src == some (7, [rdE 0 4 7]) &&
  [Target.rv64, .rv32].all fun t => (coreTrace t src).map (·.2) == some [rdE 0 4 0]
-- but not of the type that the tag names
#guard surfTrace [("v", [7, 0, 0, 0])] "volatile struct s { int x; } w; struct s v; int main(void) { return v.x; }" == some (7, [])
-- in a block, for an automatic object, whose type has a declaration of its own (`Ast.storeUnit`), and
-- for one with static storage duration
#guard (lunitOf "int main(void) { volatile struct { int x; } v = {3}, *p = &v; return p->x; }").isSome
#guard coreTrace .rv64 "int main(void) { volatile struct { int x; } v = {3}, *p = &v; return p->x; }" == some (3, [wrE 0 4 3, rdE 0 4 3])
-- the other declarators have the same type, and not that of an earlier definition without a tag (§6.7.2.3p5)
#guard lunitOf "int main(void) { struct { char c; } q; const struct { int x; } v = {3}, w; _Static_assert(sizeof w == sizeof(int), \"\"); return 0; }" == some ["main"]
#guard (lunitOf "int main(void) { static volatile struct { int x; } v = {3}; return v.x; }").isSome
#guard coreTrace .rv64 "int main(void) { static volatile struct { int x; } v = {3}; return v.x; }" == some (3, [rdE 0 4 3])
#guard bothReject "typedef const struct { int x; } T; T v; int main(void) { v.x = 1; return 0; }"

-- volatile bit-fields: one access is one of the unit of the declared type (§6.7.3p7,
-- docs/planning/10-volatile.md), with its value as a number
def volBits : List (String × Int × List (Bool × Nat × Nat × Int)) := [
  -- an assignment loads the unit after the right operand and stores it; `++` loads it once
  ("struct s { volatile unsigned a : 3, b : 7; }; static struct s g; int main(void) { g.a = 5; g.b++; return g.a; }",
    5, [rdE 0 4 0, wrE 0 4 5, rdE 0 4 5, wrE 0 4 13, rdE 0 4 13]),
  -- a volatile structure, of members that are not
  ("struct s { unsigned a : 3, b : 7; }; static volatile struct s g; int main(void) { g.b = 2; return g.b; }",
    2, [rdE 0 4 0, wrE 0 4 16, rdE 0 4 16]),
  -- a bit-field that fills its unit is stored without a load
  ("struct s { volatile unsigned a : 32; }; static struct s g; int main(void) { g.a = 7; return 0; }", 0, [wrE 0 4 7]),
  -- the unit has the size of the declared type; a `_Bool` is accessed as an `unsigned char`. `c`
  -- has the bits 4 to 12, and its unit the bits of `a` and `b` too: 5 + 8 + 256 * 16
  ("struct s { volatile unsigned char a : 3; volatile _Bool b : 1; volatile unsigned short c : 9; };
    static struct s g = {5, 1, 256}; int main(void) { return g.a + g.b + (g.c == 256); }", 7,
    [rdE 0 1 13, rdE 0 1 13, rdE 0 2 4109]),
  ("struct s { volatile unsigned long long a : 40; }; static struct s g = {9}; int main(void) { return g.a; }",
    9, [rdE 0 8 9]),
  -- another member in the unit: the widest narrower one without it, or the bytes
  ("struct s { char c; volatile unsigned a : 8, b : 16; }; static struct s g = {1, 2, 3}; int main(void) {
    return g.a * 10 + g.b; }", 23, [rdE 0 1 2, rdE 1 2 3]),
  -- `: 0` ends the unit, and so does a flexible array member (§3.14p3, §6.7.2.1p18)
  ("struct s { volatile unsigned a : 8; char : 0; volatile unsigned b : 8; }; static struct s g = {4, 5}; int main(void) {
    g.a = 6; return g.b; }", 5, [wrE 0 1 6, rdE 1 1 5]),
  -- the bits and the padding of an automatic object that is not initialized are zeros
  ("struct s { volatile unsigned a : 3; }; int main(void) { struct s x; x.a = 1; return x.a; }", 1,
    [rdE 0 4 0, wrE 0 4 1, rdE 0 4 1])]
#guard volBits.all fun (src, r, tr) => (lunitOf src).isSome &&
  coreTrace .rv64 src == some (r, tr) && coreTrace .rv32 src == some (r, halves tr)
-- one that crosses the boundary of every unit without another member is accessed by its bytes, and is
-- outside the fragment
#guard
  let src := "struct s { char c; volatile unsigned a : 20; }; static struct s g = {1, 2}; int main(void) { return g.a; }"
  lunitOf src == none && coreTrace .rv64 src == some (2, [rdE 0 1 2, rdE 1 1 0, rdE 2 1 0])
/-- As `volExprs`, over `struct s { volatile unsigned a : 3, b : 5; int c; } g`, whose bytes are
0x2b, 0, 0, 0 (so `a` is 3 and `b` 5) and those of 9, and a pointer `volatile struct t *p` to an
object `h` of `struct t { unsigned short d : 9; short e; }`, 0x0107 and 4: `d` is 263. -/
def volBitExprs : List (String × Int × List (Bool × Nat × Nat × Int)) := [
  ("g.a", 3, [rdE 0 4 43]),
  ("(g.b)", 5, [rdE 0 4 43]),
  ("g.a + g.c", 12, [rdE 0 4 43]),
  -- the right operand first, then a load and a store of the unit; the value is the one stored (§6.5.16p3)
  ("g.a = 9", 1, [rdE 0 4 43, wrE 0 4 41]),
  ("g.b = (g.a = 4) + 1", 5, [rdE 0 4 43, wrE 0 4 44, rdE 0 4 44, wrE 0 4 44]),
  ("g.a = 2.75", 2, [rdE 0 4 43, wrE 0 4 42]),
  -- one load and one store (§6.5.16.2p3, §6.5.2.4p2, §6.5.3.1p2)
  ("g.b += 4", 9, [rdE 0 4 43, wrE 0 4 75]),
  ("g.b <<= 1", 10, [rdE 0 4 43, wrE 0 4 83]),
  ("g.a++", 3, [rdE 0 4 43, wrE 0 4 44]),
  ("++g.a", 4, [rdE 0 4 43, wrE 0 4 44]),
  ("g.b--", 5, [rdE 0 4 43, wrE 0 4 35]),
  ("(&g)->a = 0", 0, [rdE 0 4 43, wrE 0 4 40]),
  ("p->d", 263, [rdE 0 2 263]),
  ("p->d -= 7", 256, [rdE 0 2 263, wrE 0 2 256]),
  ("(p + 0)->d++", 263, [rdE 0 2 263, wrE 0 2 264]),
  ("(int)sizeof g", 8, []),
  ("(0, g.a)", 3, [rdE 0 4 43]),
  ("g.a ? g.b : 0", 5, [rdE 0 4 43, rdE 0 4 43])]
def volBitPre : String := "struct s { volatile unsigned a : 3, b : 5; int c; }; struct t { unsigned short d : 9; short e; };
  struct s g = {3, 5, 9}; struct t h = {263, 4}; volatile struct t *p = &h; int main(void) { return "
#guard volBitExprs.all fun (e, r, tr) => (lunitOf (volBitPre ++ e ++ "; }")).isSome &&
  coreTrace .rv64 (volBitPre ++ e ++ "; }") == some (r, tr) && coreTrace .rv32 (volBitPre ++ e ++ "; }") == some (r, halves tr)
-- and by the surface semantics itself, but for those through the pointer
def volBitObjs : List (String × List Nat) := [("g", [43, 0, 0, 0, 9, 0, 0, 0])]
#guard volBitExprs.all fun (e, r, tr) => e.contains 'p' || surfTrace volBitObjs (volBitPre ++ e ++ "; }") == some (r, tr)
-- two volatile bit-fields of one unit are two objects, so unsequenced accesses to them are defined; two accesses
-- to one are not (§5.1.2.3p2, §6.5p2)
#guard [("g.a + g.b", 8, [rdE 0 4 43, rdE 0 4 43]),
    ("(g.a = 1) + (g.b = 2)", 3, [rdE 0 4 43, wrE 0 4 41, rdE 0 4 41, wrE 0 4 17]),
    ("(g.a ^= (g.b = 2))", 1, [rdE 0 4 43, wrE 0 4 19, rdE 0 4 19, wrE 0 4 17])].all fun (e, r, tr) =>
  surfTrace volBitObjs (volBitPre ++ e ++ "; }") == some (r, tr) && coreTrace .rv64 (volBitPre ++ e ++ "; }") == some (r, tr)
#guard ["g.a + g.a", "(g.a = 1) + g.a", "g.b++ + g.b", "(g.a = 1) + (g.a = 2)", "(g.a += g.a)"].all fun e =>
  (lunitOf (volBitPre ++ e ++ "; }")).isSome && surfTrace volBitObjs (volBitPre ++ e ++ "; }") == none

-- volatile `float` and `double` objects: each read and each store is one access of their size, observed
-- with the encoding (§6.7.3p7, §6.2.6.1p1); the value of an assignment is not read back (§6.5.16p3)
def volFlts : List (String × Int × List (Bool × Nat × Nat × Int)) := [
  ("volatile float f = 1.5f; static volatile double d; int main(void) { d = f; f = 2; return (int)(d * 2); }", 3,
    [rdE 0 4 0x3fc00000, wrE 1 8 0x3ff8000000000000, wrE 0 4 0x40000000, rdE 1 8 0x3ff8000000000000]),
  ("volatile float f; volatile double d; int main(void) { return (int)(f = d = 3); }", 3,
    [wrE 0 8 0x4008000000000000, wrE 1 4 0x40400000]),
  ("int main(void) { volatile float a = 3; const volatile double b = a; return b; }", 3,
    [wrE 0 4 0x40400000, rdE 0 4 0x40400000, wrE 1 8 0x4008000000000000, rdE 1 8 0x4008000000000000]),
  ("struct s { int x; volatile float f; }; int main(void) { struct s a[2]; volatile double w[2], *p = &w[1]; a[1].f = 0.5f;
    *p = a[1].f; return (int)(p[0] * 10); }", 5,
    [wrE 0 4 0x3f000000, rdE 0 4 0x3f000000, wrE 1 8 0x3fe0000000000000, rdE 1 8 0x3fe0000000000000]),
  -- `op=`, `++` and `--` read the object once and store it once (§6.5.16.2p3, §6.5.2.4p2)
  ("volatile float f = 1.5f; int main(void) { f += 1; f--; ++f; return (int)f++; }", 2,
    [rdE 0 4 0x3fc00000, wrE 0 4 0x40200000, rdE 0 4 0x40200000, wrE 0 4 0x3fc00000, rdE 0 4 0x3fc00000,
      wrE 0 4 0x40200000, rdE 0 4 0x40200000, wrE 0 4 0x40600000]),
  -- through an lvalue with a side effect, which is evaluated once
  ("static volatile double a[2] = {1, 2}; static int i; int main(void) { a[i++] *= 3; return (int)a[0] + i; }", 4,
    [rdE 0 8 0x3ff0000000000000, wrE 0 8 0x4008000000000000, rdE 0 8 0x4008000000000000]),
  -- an integer object and a floating operand (§6.3.1.8, §6.3.1.4p1)
  ("volatile int v = 5; int i; volatile unsigned char a[2] = {7, 9}; int main(void) { v += 2.6; a[i++] *= 1.5f; return v * 100 + a[0]; }", 710,
    [rdE 0 4 5, wrE 0 4 7, rdE 1 1 7, wrE 1 1 10, rdE 0 4 7, rdE 1 1 10]),
  ("static volatile float a[2] = {1, 2}; static volatile int i; int main(void) { a[i]++; return (int)a[0]; }", 2,
    [rdE 0 4 0, rdE 1 4 0x3f800000, wrE 1 4 0x40000000, rdE 1 4 0x40000000])]
#guard volFlts.all fun (src, r, tr) => (lunitOf src).isSome &&
  coreTrace .rv64 src == some (r, tr) && coreTrace .rv32 src == some (r, halves tr)
-- the surface semantics itself, without floating operators, which this evaluation does not have
def volFltObjs : List (String × List Nat) := [("f", [0, 0, 192, 63]), ("g", [0, 0, 64, 64])]
def volFltSrc (e : String) : String := "volatile float f, g; int main(void) { return " ++ e ++ "; }"
#guard [("(f, 1)", 1, [rdE 0 4 0x3fc00000]),
    ("(f = g, 3)", 3, [rdE 0 4 0x40400000, wrE 1 4 0x40400000]),
    ("(f, 2) + (g, 3)", 5, [rdE 0 4 0x3fc00000, rdE 1 4 0x40400000]),
    ("(f = 2, 2) + (g, 3)", 5, [wrE 0 4 0x40000000, rdE 1 4 0x40400000])].all fun (e, r, tr) =>
  surfTrace volFltObjs (volFltSrc e) == some (r, tr)
#guard ["(f, 2) + (f, 3)", "(f = 2, 2) + (f, 3)", "(f = 2, 2) + (f = 1, 3)", "(f = (f = 1), 3)"].all fun e =>
  (lunitOf (volFltSrc e)).isSome && surfTrace volFltObjs (volFltSrc e) == none

-- `op=`, `++` and `--` on volatile pointers (§6.5.6p8): the pointer is read once and stored once
#guard inRun "int x[4] = {1, 2, 3, 4}; int *volatile p = x; int main(void) { p += 2; int r = *p; r = r * 10 + *p++; r = r * 10 + *p; r = r * 10 + *--p; p -= 1; r = r * 10 + *p--; return r % 1000 + (p == x); }" 433
#guard inRun "int x[4] = {1, 2, 3, 4}; static int n; int one(void) { n++; return 1; } struct s { int *volatile p; } a[2] = {{x}, {x}}; int main(void) { int i = 0; a[i++].p += one(); (&a[1])->p++; *a[1].p++ = 7; return i * 100 + *a[0].p * 10 + (int)(a[1].p - x) + x[1] + n; }" 180
#guard inRun "char s[] = \"abc\"; const char *volatile end = s; int main(void) { while (*end++) ; return (int)(end - s); }" 4
#guard ["p++ == p", "p++ - p++", "(p += 1) == p"].all fun e =>
  let src := "int *volatile p; int x = 7; int main(void) { return " ++ e ++ "; }"
  (lunitOf src).isSome && surfTrace [("p", List.replicate 8 0), ("x", [7, 0, 0, 0])] src == none
#guard coreTrace .rv64 "int x[2]; int *volatile p = x; int main(void) { p++; return p - x; }" |>.any fun (r, tr) =>
  r == 1 && tr.map (fun e => (e.1, e.2.1, e.2.2.1)) == [rdE 0 8 0, wrE 0 8 0, rdE 0 8 0].map fun e => (e.1, e.2.1, e.2.2.1)

-- volatile parameters (§6.9.1p9): the accesses in the body are effects, the call has none
#guard inRun "int f(int *volatile p, volatile int n, volatile double d) { p += n; n--; d *= 2; return *p * 100 + n * 10 + (int)d; } int x[3] = {1, 2, 3}; int main(void) { return f(x, 2, 1.5) - 100; }" 213
#guard inRun "int f(int a[volatile const 2], const volatile unsigned char c) { return a[1] + c; } int x[2] = {1, 2}; int main(void) { return f(x, 300); }" 46
#guard inRun "struct s { int a; char b; }; int f(volatile struct s s, struct s volatile *p) { s.a += p->a; return s.a + s.b; } int main(void) { struct s x = {3, 4}; return f(x, &x); }" 10
#guard bothReject "int f(const volatile int n) { n = 1; return n; } int main(void) { return f(1); }"
-- unsequenced (§6.5p2)
#guard lunitOf "int f(volatile int n) { return n + n; } int main(void) { return f(1); }" != none

-- outside the fragment:
-- the value of `d++` for a volatile `long double`, and `op=` with a floating operand on a volatile bit-field
def volOut : List String := [
  "volatile long double d; int main(void) { return d++; }",
  "struct s { volatile int b : 3; } a; int main(void) { a.b += 1.5; return 0; }",
  -- a bit-field, or a `long double`, of a volatile aggregate that is initialized while the program
  -- runs, also one that is left out, and a volatile compound literal
  "struct s { int x; int b : 3; }; int main(void) { volatile struct s a = {1, 2}; return a.x; }",
  "int main(void) { volatile long double a[1] = {1}; return 0; }",
  "struct s { int x; long double d; }; int main(void) { volatile struct s a = {1}; return a.x; }",
  "int main(void) { return *(volatile int[1]){3}; }",
  -- the value of `b++` for a `_Bool`
  "volatile _Bool b; int main(void) { b++; return 0; }"]
#guard volOut.all fun src => lunitOf src == none && elabOk src
-- structures and unions as wholes with a volatile object in them, or volatile themselves
-- (§6.5.16.1p2): their bytes are read and stored, which is no access to a volatile
-- object (§6.7.3p7, implementation-defined), so the trace has only the members' accesses
def volWhole : List (String × Int × List (Bool × Nat × Nat × Int)) := [
  ("struct s { volatile int x; int y; }; static struct s g = {1, 2}; static struct s f(struct s p) { p.y += 5;
    return p; } int main(void) { struct s a, b; a = g; b = f(a); struct s c = b, d[2] = {c, a};
    b = 1 ? c : a; (a, 1); a; return b.y * 10 + d[0].y + d[1].y; }", 79, []),
  ("struct s { int x, y; }; static volatile struct s v; static struct s g = {3, 4}; int main(void)
    { struct s t; v = g; t = v; return t.y * 10 + v.x; }", 43, [rdE 0 4 3]),
  ("struct t { int y; struct s { volatile int x[2]; } s; }; static struct t a, b; int main(void)
    { a.s.x[1] = 6; b = a; return b.s.x[1]; }", 6, [wrE 0 4 6, rdE 1 4 6])]
#guard volWhole.all fun (src, r, tr) => (lunitOf src).isSome &&
  coreTrace .rv64 src == some (r, tr) && coreTrace .rv32 src == some (r, halves tr)
-- a volatile member of a value that is no lvalue (§6.5.2.3p3): that of a call is read from
-- the object that keeps it (§6.2.4p8); that of an assignment is outside
#guard inRun "struct s { volatile int x; }; static struct s f(void) { struct s r; r.x = 4; return r; } int main(void) { return f().x; }" 4
#guard outRun "struct s { volatile int x; }; static struct s a = {4}, b; int main(void) { return (b = a).x; }" 4
-- but the declarations alone, with no access, and the other members are
-- of the fragment
def volIn : List String := [
  "struct s { volatile int x; int y; }; struct s a; int main(void) { struct s b; b.y = a.x; return b.y; }",
  "struct s { volatile int x; int y; }; int main(void) { struct s b = {1, 2}; return b.x + b.y; }",
  "volatile double d; struct s { volatile float f; int y; } a; int main(void) { return a.y; }",
  "volatile int a[2][3]; int main(void) { a[1][2] = 4; return a[1][2]; }",
  "volatile _Bool b; int main(void) { b |= 1; --b; return b; }",
  "typedef volatile int vi; vi a, *p = &a; int main(void) { *p = 3; return a; }",
  "typedef struct { volatile int x; } T; T a; const volatile int c = 1; int main(void) { return a.x + c; }",
  "extern volatile int v; volatile int v = 3; int main(void) { return v; }",
  "volatile int v; int main(void) { for (volatile int i = 0; i < 3; i += 1) v += i; return v; }",
  "volatile const int *f(const volatile int *p) { return p + 1; } int main(void) { return 0; }",
  "int main(void) { volatile int a[2]; a[0] = 1; a[1] = a[0]; return a[1]; }"]
#guard volIn.all fun src => (lunitOf src).isSome && elabOk src
-- the registers of a device, at a constant address (§6.3.2.3p5): what an access to them does depends on the platform
-- (`Surface.lean`)
def volDevice : List String := [
  "int main(void) { *(volatile unsigned char *)0x10000000 = 72; return 0; }",
  "struct uart { unsigned char thr, lsr; };\n#define U ((volatile struct uart *)0x10000000)\nint main(void) { return U->lsr; }",
  "typedef struct { volatile unsigned cr; int x; } T; int main(void) { T *t = (T *)(0x40000000u + 0x100); t->cr = 1; return 0; }",
  "typedef struct { volatile unsigned a[2]; } T; int main(void) { return ((T *)(unsigned long)0x1000)->a[1]; }",
  "struct uart { volatile unsigned char thr, ier; }; int main(void) { ((struct uart *)0x10000000)->ier |= 1; return 0; }",
  "enum { BASE = 4096 }; volatile int *const reg = (volatile int *)BASE; int main(void) { return *reg; }",
  "int main(void) { typedef volatile int reg; struct s { int x; } a; return *(volatile int *)16 + a.x; }"]
#guard volDevice.all fun src => (lunitOf src).isSome && elabOk src
-- a null pointer, one to other objects, and `offsetof`
#guard ["int main(void) { volatile int *p = (volatile int *)0; return p == 0; }",
  "int main(void) { return (int *)16 == 0; }",
  "struct s { int x; volatile int y; }; int main(void) { return (int)(unsigned long)&((struct s *)0)->y; }"].all
  fun src => (lunitOf src).isSome
-- a `const volatile` object is not assigned to (§6.5.16p2)
#guard bothReject "volatile const int v = 1; int main(void) { v = 2; return v; }"
#guard bothReject "volatile const int v = 1; int main(void) { v++; return v; }"
-- a pointer to a volatile type is not assigned to one that is not
-- (§6.5.16.1p1)
#guard bothReject "volatile int v; int main(void) { int *p = &v; return *p; }"
#guard (lunitOf "int v; int main(void) { volatile int *p = &v; return *p; }").isSome

/-! ### `offsetof` in integer constant expressions (§7.19p3, §6.6p6) -/

/-- The type and the value of an integer constant expression at the end of
the declarations `ds`, as the size of an array of `char`. -/
def offBoth (ds e : String) : Option Int :=
  let src := "#include <stddef.h>\n" ++ ds ++ " char z[" ++ e ++ "]; int main(void) { return sizeof z; }"
  if (lunitOf src).isSome then coreRun src else none

#guard offBoth "struct s { char c; int x; };" "offsetof(struct s, x)" == some 4
#guard offBoth "typedef struct { char c; short v[4]; } T;" "offsetof(T, v[3])" == some 8
#guard offBoth "enum { I = 1 }; struct p { char t; short v[3]; }; typedef struct { char k; struct p in[2]; } T;"
  "offsetof(T, in[I].v[I + 1])" == some 16
#guard offBoth "struct u { char c; union { long l; char b[8]; } v; };" "offsetof(struct u, v.b[7])" == some 15
#guard offBoth "struct a { char c; struct { short x; struct { char y, z; }; }; };" "offsetof(struct a, z)" == some 5
#guard offBoth "union w { char c; long l; }; struct s { char c; _Alignas(16) union w w; };" "offsetof(struct s, w) + sizeof(char)"
  == some 17
#guard offBoth "struct s { volatile unsigned a; const volatile unsigned b[2]; };" "(offsetof(struct s, b[1]))" == some 8
-- a member after bit-fields, but no bit-field (§7.19p3)
#guard offBoth "struct s { char c; unsigned a : 3; int x; };" "offsetof(struct s, x)" == some 4
-- static assertions (§6.7.10), enumerators, bounds of arrays in blocks and
-- `static` initializers
def offIn : List String := [
  "struct s { char c; int x; }; _Static_assert(offsetof(struct s, x) == 4, \"\"); int main(void) { return 0; }",
  "struct s { char c; int x; }; _Static_assert(offsetof(struct s, c) == 0 && offsetof(struct s, x) > 0, \"\"); int main(void) { return 0; }",
  "typedef struct { char c; int x[2]; } T; enum { E = offsetof(T, x[1]), F }; int main(void) { return E + F; }",
  "struct s { char c; int x; }; int main(void) { char a[offsetof(struct s, x)]; static int n = offsetof(struct s, x); return sizeof a + n; }",
  "int main(void) { struct s { char c; int x; }; enum { E = offsetof(struct s, x) }; char a[offsetof(struct s, x)]; return sizeof a + E; }",
  -- the address of a member, written without `offsetof`
  "struct s { char c; int x; }; char z[(size_t)(&(((struct s *)0)->x))]; int main(void) { return sizeof z; }"]
#guard offIn.all fun src => (lunitOf ("#include <stddef.h>\n" ++ src)).isSome && elabOk ("#include <stddef.h>\n" ++ src)
#guard coreRun ("#include <stddef.h>\n" ++ offIn[2]!) == some 17
#guard coreRun ("#include <stddef.h>\n" ++ offIn[4]!) == some 8
-- the value is that of `size_t` (§6.6p11): `-1` is no less than it
#guard offBoth "struct s { char c; int x; };" "(offsetof(struct s, x) - 5 > 0) + 1" == some 2
-- an assertion that fails, a member that is none, a bit-field and an
-- element the array does not have
def offBad : List String := [
  "struct s { char c; int x; }; _Static_assert(offsetof(struct s, x) == 5, \"\"); int main(void) { return 0; }",
  "struct s { char c; int x; }; _Static_assert(offsetof(struct s, y) == 4, \"\"); int main(void) { return 0; }",
  "struct s { char c; unsigned x : 2; }; _Static_assert(offsetof(struct s, x) == 1, \"\"); int main(void) { return 0; }",
  "struct s; _Static_assert(offsetof(struct s, x) == 4, \"\"); int main(void) { return 0; }"]
#guard offBad.all fun src => bothReject ("#include <stddef.h>\n" ++ src)
#guard lunitOf "#include <stddef.h>\nstruct s { char c, x[2]; }; char z[offsetof(struct s, x[3])]; int main(void) { return 0; }" == none
-- the address of a member of an object is no integer constant (§6.6p6)
#guard bothReject "struct s { char c; int x; } a; char z[(unsigned long)&a.x]; int main(void) { return 0; }"
-- not in the constants of `case` labels and of designators: outside the fragment
def offOut : List String := [
  "struct s { char c; int x; }; int main(void) { switch (4) { case offsetof(struct s, x): return 1; } return 0; }",
  "struct s { char c; int x; }; int main(void) { int a[] = { [offsetof(struct s, x)] = 1 }; return a[4]; }"]
#guard offOut.all fun src => lunitOf ("#include <stddef.h>\n" ++ src) == none && elabOk ("#include <stddef.h>\n" ++ src)

/-! ### Members of the value of a call (§6.5.2.3p3, §6.2.4p8) -/

/-- Declarations for the tests of members of the values of calls. -/
def callDs : String := "struct in { short h; unsigned char k; }; typedef struct { int x; struct in i; double d; int *p; int a[2]; } T;
  static int n; static T mk(int k) { T r = { k, { 3, 4 }, 0.5, &n, { 5, 6 } }; n = n * 10 + k; return r; }
  struct fixed { const int id; }; struct fixed fx(void) { struct fixed f = { 8 }; return f; } const struct in ci(void) { struct in i = { 1, 2 }; return i; }
  union u { int i; unsigned char b[4]; }; union u un(int k) { union u v; v.i = k; return v; }
  struct bits { unsigned a : 3; int c; }; struct bits bi(void) { struct bits b = { 5, 6 }; return b; } "

/-- What `lunit` and the interpreter say of a program after `callDs`. -/
def callBoth (src : String) : Bool × Option Int := ((lunitOf (callDs ++ src)).isSome, coreRun (callDs ++ src))

-- the call is evaluated once, where it stands
#guard callBoth "int main(void) { int r = mk(2).x; return r * 100 + n; }" == (true, some 202)
#guard callBoth "int main(void) { return mk(2).i.k + (mk)(3).x; }" == (true, some 7)
#guard callBoth "int main(void) { return mk(mk(2).x + 1).x + mk(1).i.k; }" == (true, some 7)
#guard callBoth "int main(void) { *mk(1).p = 7; return n; }" == (true, some 7)
#guard callBoth "int main(void) { return mk(1).d > 0; }" == (true, none)
#guard callBoth "int main(void) { return ci().h + un(9).i; }" == (true, some 10)
-- in a condition, the clauses of `for`, a `switch`, an operand that may not
-- be evaluated, and one that is not
#guard callBoth "int main(void) { int i = 0, s = 0; while (mk(i).x < 3) i++; for (int j = mk(1).x; mk(j).x < 3; j += mk(1).x) s++; return i * 10 + s; }"
  == (true, some 32)
#guard callBoth "int main(void) { if (mk(1).x) switch (mk(2).x) { case 2: return n; } return 0; }" == (true, some 12)
#guard callBoth "int main(void) { 0 && mk(1).x; return n + (1 ? mk(2) : mk(3)).x + (mk(4), mk(5)).x; }" == (true, some 7)
-- the function that contains the call itself
#guard callBoth "T rec(int k) { T r = mk(0); if (k) r.x = rec(k - 1).x + k; return r; } int main(void) { return rec(4).x; }"
  == (true, some 10)
-- a variable of the name of the tag (§6.2.3p1)
#guard callBoth "static int g(struct in in) { struct in small = in; return ci().h + in.k + small.h; } int main(void) { struct in in = { 4, 5 }; return g(in); }"
  == (true, some 10)
-- through a pointer to a function, also in the place of the function, and an element of an
-- array member that is read
#guard callBoth "int main(void) { T (*f)(int) = mk; return f(3).x; }" == (true, some 3)
#guard callBoth "int main(void) { T (*mk)(int) = 0; return mk ? mk(3).x : 1; }" == (true, some 1)
#guard callBoth "int main(void) { return mk(3).a[1]; }" == (true, some 6)
#guard callBoth "int main(void) { return un(3).b[0]; }" == (true, some 3)
-- outside: another meaning of the name of the function's type where the call is,
-- a `const` or `volatile` member
def callOut : List (String × Int) := [
  ("int main(void) { struct in { int a; } b = { 2 }; return ci().h + b.a; }", 3),
  ("int main(void) { int T = 2; return mk(3).x + T; }", 5),
  ("int main(void) { enum in { A } in = A; return ci().h + in; }", 1),
  ("int main(void) { struct in; { int in = 1; return ci().h + in; } }", 2),
  ("int f(int T) { return mk(3).x + T; } int main(void) { return f(4); }", 7),
  ("int main(void) { return fx().id; }", 8),
  -- `sizeof` of a member of a value of an integer type, which `bfExpr` takes
  -- for a bit-field
  ("int main(void) { return sizeof(mk(1).x) + n; }", 4)]
#guard callOut.all fun p => callBoth p.1 == (false, some p.2)
#guard callBoth "int main(void) { return bi().a; }" == (true, some 5)
#guard callBoth "int main(void) { return sizeof(mk(1).i) + n; }" == (true, some 4)
-- no lvalue (§6.5.2.3p3): not assigned to, nor the operand of `&`
#guard bothReject (callDs ++ "int main(void) { mk(1).x = 2; return 0; }")
#guard bothReject (callDs ++ "int main(void) { mk(1).x++; return 0; }")
#guard bothReject (callDs ++ "int main(void) { return &mk(1).x != 0; }")
#guard bothReject (callDs ++ "int main(void) { return mk(1).y; }")
#guard bothReject (callDs ++ "int main(void) { return mk(1)->x; }")
#guard bothReject (callDs ++ "int main(void) { return n().x; }")
-- a structure that is not complete (§6.5.2.2p1)
#guard bothReject "struct s; struct s f(void); int main(void) { return f().x; }"

/-! ### Parameters of array types that typedef names name (§6.7.6.3p7, §6.7.8p3) -/

#guard lunitOf "typedef double m[2][2]; double f(m a, int i) { return a[i][1]; } int main(void) { m a = {{1, 2}, {3, 4}}; return f(a, 1) == 4; }"
  == some ["f", "main"]
def tdParam : List (String × Int) := [
  ("typedef int m[2][3]; int f(m a) { return a[1][2]; } int main(void) { m a = {{1, 2, 3}, {4, 5, 6}}; return f(a); }", 6),
  ("typedef int v[3]; int f(v a[2]) { return a[1][2]; } int main(void) { v a[2] = {{1, 2, 3}, {4, 5, 6}}; return f(a); }", 6),
  ("typedef int v[3]; int f(v a[][2]) { return a[0][1][2]; } int main(void) { v a[1][2] = {{{1, 2, 3}, {4, 5, 6}}}; return f(a); }", 6),
  ("typedef int v[3]; int f(v[], v a[2]); int f(v *a, v *b) { return 0; } int g(v a) { a[0] = 9; return a[1]; } int main(void) { v a = {1, 2, 3}; return g(a) + a[0]; }", 11),
  ("struct p { int x, y; }; typedef struct p ps[2]; int f(ps); int f(ps p) { return p[1].y; } int main(void) { ps p = {{1, 2}, {3, 4}}; return f(p); }", 4),
  ("typedef int m[2][2]; int f(const m a) { return a[1][0]; } int main(void) { const m a = {{1, 2}, {3, 4}}; return f(a); }", 3)]
#guard tdParam.all fun p => (lunitOf p.1).isSome && coreRun p.1 == some p.2
-- the qualifiers are those of the elements (§6.7.3p9)
#guard bothReject "typedef int m[2][2]; void f(const m a) { a[1][0] = 1; } int main(void) { return 0; }"
-- the parameter is a pointer, not an array: it may be assigned to
#guard coreRun "typedef int v[3]; int f(v a) { a++; return *a + (int)sizeof a; } int main(void) { v a = {1, 2, 3}; return f(a); }" == some 10
-- an array of elements of an incomplete type (§6.7.6.2p1), and a parameter
-- of another type than that of the prototype (§6.7p4)
#guard bothReject "typedef int o[]; int f(o a[2]) { return 0; } int main(void) { return 0; }"
#guard bothReject "typedef int o[]; int f(o a[2]); int main(void) { return 0; }"
-- only the last member of a structure may have such a type (§6.7.2.1p3)
#guard bothReject "typedef int A[]; struct S { A a; int n; }; int main(void) { return 0; }"
-- no object has the type itself (§6.7p7), and an array has no such elements (§6.7.6.2p1)
#guard bothReject "typedef int A[]; int main(void) { A a; return 0; }"
#guard bothReject "typedef int A[]; A a[2]; int main(void) { return 0; }"
#guard bothReject "typedef int A[]; int main(void) { return sizeof(A); }"

/-! ## Enumeration constants in type names (§6.7.7, §6.7.6.2p1) -/

#guard inRun "enum { N = 4 }; int main(void) { return sizeof(int[N]) + ((int[N]){ 1, 2 })[1]; }" 18
#guard inRun "enum { N = 4 }; int main(void) { int a[N]; int (*p)[N] = (int (*)[N])&a; (*p)[1] = 3; return a[1]; }" 3
-- one that the function declares again is another (§6.2.1p4): outside, and no size of an array if it is an object
#guard outRun "enum { N = 4 }; int main(void) { enum { N = 7 }; return sizeof(char[N]); }" 7
#guard bothReject "enum { N = 4 }; int main(void) { int N = 3; return sizeof(char[N]); }"
#guard bothReject "int main(void) { return sizeof(char[N]); } enum { N = 4 };"

/-! ## Declarations with `extern` in a block (§6.2.2p4) -/

-- the object of file scope, also where an inner declaration hides it (§6.2.1p4)
#guard inRun "int v = 5; int main(void) { int v = 1; { extern int v; v += 2; } { extern int v; return v; } }" 7
#guard inRun "typedef int T; T v = 5; int main(void) { typedef long T; T w = 1; { extern int v; w += v; } return w; }" 6
#guard inRun "int v = 3; int main(void) { extern int v; static int *p = &v; v = 4; { int v[2] = { 1, 2 }; return *p + v[1]; } }" 6
#guard inRun "static int s = 7; int f(void) { extern int s; return ++s; } int main(void) { return f() + s; }" 16
-- of the same type, without an initializer (§6.7.9p5), and not in the scope of another declaration of the
-- identifier, which has no linkage (§6.7p3)
#guard bothReject "int v; int main(void) { int v; { extern long v; } return 0; }"
#guard bothReject "int v; int main(void) { int v; { extern int v = 1; } return 0; }"
#guard bothReject "int v; int main(void) { int v; extern int v; return 0; }"
#guard bothReject "int v; int main(void) { extern int v; static int v; return 0; }"
#guard bothReject "int v; int f(int v) { extern int v; return 0; } int main(void) { return 0; }"
-- where a local declaration hides one with internal linkage, the identifier has both linkages, which is
-- undefined (§6.2.2p4, p7): the elaborator rejects it (`lnoStatic`)
#guard !elabOk "static int v; int main(void) { int v; { extern int v; } return 0; }"

/-! ## Pointers to arrays of unknown size (§6.7.6.2p4) -/

-- they point to an array of any size: the types are compatible (§6.7.6.2p6), so one is initialized with
-- the address of the array, assigned (§6.5.16.1p1), passed (§6.5.2.2p7) and returned (§6.8.6.4p3)
#guard inRun "int g[3] = { 1, 2, 3 }; int (*q)[] = &g; int main(void) { int (*p)[] = &g; int m[2] = { 4, 5 }; int s = (*p)[2] + **p + (*q)[1]; p = &m; return s + (*p)[1]; }" 11
#guard inRun "int f(int (*a)[], int i) { return (*a)[i]; } int g(int (*a)[2]) { return (*a)[0]; } int main(void) { int m[2] = { 4, 5 }; int (*p)[] = &m; return f(&m, 1) * 10 + g(p); }" 54
#guard inRun "typedef int (*row)[]; int m[2] = { 4, 5 }; row f(void) { return &m; } struct s { char (*t)[]; }; int main(void) { char c[] = \"ab\"; struct s v; v.t = &c; return (*f())[1] + ((*v.t)[1] == 'b'); }" 6
-- the elements of the array may be arrays, but of a known size (§6.7.6.2p1)
#guard inRun "int main(void) { int m[2][3] = { { 1, 2, 3 }, { 4, 5, 6 } }; int (*p)[][3] = &m; return (*p)[1][2]; }" 6
#guard bothReject "int main(void) { int m[2][3]; int (*p)[2][] = &m; return 0; }"
-- a compatible type is chosen by a generic selection (§6.5.1.1p3), and no two may be compatible (p2)
#guard inRun "int main(void) { int m[2]; int (*p)[] = &m; return _Generic(p, int (*)[3]: 1, default: 2) * 10 + _Generic(&m, int (*)[3]: 1, int (*)[2]: 3, default: 2); }" 13
#guard bothReject "int main(void) { return _Generic(1, int (*)[]: 1, int (*)[3]: 2, default: 3); }"
-- a function may be called through a type compatible with its own, and not through another (§6.5.2.2p9)
#guard inRun "typedef int (*row)[]; typedef int fn(row); int f(int (*a)[2]) { return (*a)[1]; } int main(void) { int m[2] = { 4, 5 }; fn *q = (fn *)f; return q(&m); }" 5
#guard (lunitOf "typedef int (*row)[4]; typedef int fn(row); int f(int (*a)[2]) { return (*a)[1]; } int main(void) { int m[4] = { 4, 5 }; fn *q = (fn *)f; return q(&m); }").isSome
#guard coreRunF "typedef int (*row)[4]; typedef int fn(row); int f(int (*a)[2]) { return (*a)[1]; } int main(void) { int m[4] = { 4, 5 }; fn *q = (fn *)f; return q(&m); }" == none
-- the array has no size (§6.5.3.4p1), the pointer does not move (§6.5.6p2), and the elements have
-- compatible types (§6.7.6.2p6)
#guard bothReject "int main(void) { int m[2]; int (*p)[] = &m; return sizeof *p; }"
#guard bothReject "int main(void) { int m[2]; int (*p)[] = &m; return p + 1 == 0; }"
#guard bothReject "int main(void) { int m[2]; int (*p)[] = &m; p++; return 0; }"
#guard bothReject "int main(void) { int m[2]; int (*p)[] = &m; return p[0][0]; }"
#guard bothReject "int main(void) { long m[2]; int (*p)[] = &m; return 0; }"
#guard bothReject "typedef int v[3]; int f(v a[2]); int f(int **a) { return 0; } int main(void) { return 0; }"

/-! ### Scopes of parameters and of statements (§6.2.1p4, p7, §6.8.4p3, §6.8.5p5) -/

-- a parameter hides the enumeration constant of its name in the rest of its list, and
-- only there (`hideId`)
#guard bothReject "enum { N = 3 }; int f(int N, int a[2][N]) { return a[0][0]; } int main(void) { return 0; }"
#guard lunitOf "enum { N = 3 }; int f(int a[2][N], int N) { return a[1][N]; } int main(void) { int a[2][3] = {{1, 2, 3}, {4, 5, 6}}; return f(a, 2); }"
  == some ["f", "main"]
#guard coreRun "enum { N = 3 }; int f(int a[2][N], int N) { return a[1][N]; } int main(void) { int a[2][3] = {{1, 2, 3}, {4, 5, 6}}; return f(a, 2); }" == some 6
-- a parameter, and what a parameter list declares, is in the scope of the body
#guard bothReject "int f(int x) { int x = 1; return x; } int main(void) { return f(0); }"
-- a type that an expression or a parameter list declares is outside the fragment
-- (`ltyName_defines`), so no scope of the semantics lacks it
def declOut : List (String × Int) := [
  ("int main(void) { enum { x = 1 }; { while (sizeof(enum { x = 2 }) == 4) break; return x; } }", 1),
  ("int main(void) { enum { x = 1 }; if (sizeof(enum { x = 2 }) == 4) return x; else return 9; }", 2),
  ("struct s { char c; }; int main(void) { do { ; } while (sizeof(struct s { int a, b; }) == 0); return sizeof(struct s); }", 1),
  ("struct s { char c; }; int f(struct s { int a, b; } *p) { return sizeof(struct s); } int main(void) { return f(0); }", 8),
  ("int f(enum { A = 7 } e) { return A; } enum { A = 3 }; int main(void) { return f(0) * 10 + A; }", 73)]
#guard declOut.all fun p => lunitOf p.1 == none && coreRun p.1 == some p.2

/-! ### Generic selections (§6.5.1.1) -/

-- the type of the controlling expression after its conversion, the association with
-- `default`, functions, lvalues, and what is not evaluated
def genIn : List (String × Int) := [
  ("int main(void) { char c = 1; const int k = 2; return _Generic(c, char: 1, int: 2) + _Generic(+c, char: 10, int: 20) + _Generic(k, long: 100, default: 0, int: 40); }", 61),
  ("int main(void) { int a[2] = {1, 2}; const char *s = \"x\"; return _Generic(a, int *: 1, default: 9) + _Generic(s, char *: 9, const char *: 2) + _Generic(&a[0], const int *: 9, int *: 4); }", 7),
  ("int f(int x) { return x + 1; } long g(long x) { return x + 2; } int main(void) { long l = 5; return _Generic(l, int: f, long: g)(l) + _Generic(1, int: f, long: g)(1); }", 9),
  ("int main(void) { int i = 1; long l = 2; _Generic(i, int: i, long: l) = 7; _Generic(l, int: i, long: l)++; return i * 10 + l; }", 73),
  ("int main(void) { int i = 1; return _Generic(i++, int: i, default: i--) * 10 + i; }", 11),
  ("struct s { int a; }; int main(void) { struct s v = {3}; int n = 4; return _Generic(v, int: 1, struct s: v).a + _Generic(n, struct s: 1, default: n); }", 7),
  ("int main(void) { int i = 3; return sizeof _Generic(i, int: i, default: 0) + _Generic(_Generic(i, int: 1L), long: i); }", 7)]
#guard genIn.all fun p => (lunitOf p.1).isSome && coreRun p.1 == some p.2
-- outside: a bit-field, `(void *)0`, type names with other declarators than pointers
def genOut : List (String × Int) := [
  ("struct s { int f : 3; } v; int main(void) { return _Generic(v.f, int: 1, default: 2); }", 1),
  ("struct s { int f : 3; } v = {2}; int main(void) { return _Generic(1, int: v.f, default: 5); }", 2),
  ("int main(void) { int *p = _Generic(1, int: (void *)0, default: 0L); return p == 0; }", 1)]
#guard genOut.all fun p => lunitOf p.1 == none && coreRun p.1 == some p.2
#guard inRun "int f(void) { return 1; } int main(void) { return _Generic(f, int (*)(void): 3, default: 4); }" 3
-- constraint violations (§6.5.1.1p2): no association fits, two compatible types, two
-- with `default`, an incomplete type
#guard bothReject "int main(void) { return _Generic(1L, int: 1, char: 2); }"
#guard bothReject "int main(void) { return _Generic(1, int: 1, signed: 2); }"
#guard bothReject "int main(void) { return _Generic(1, default: 1, default: 2); }"
#guard bothReject "typedef int t; int main(void) { return _Generic(1L, t *: 1, int *: 2, default: 0); }"
#guard inRun "int main(void) { return _Generic(1, const int: 1, int: 2, volatile int: 3, default: 4); }" 2
-- in integer constant expressions (`genScope`, §6.6p6): of static assertions, sizes of
-- arrays and enumerators, at file scope and in blocks, nested, and with an lvalue
-- or a constant as the controlling expression, of a type that a typedef name names
#guard inRun "_Static_assert(_Generic(1, int: 1, default: 0), \"\"); typedef unsigned long size; size n; struct s { char c[3]; } v; _Static_assert(_Generic(n, unsigned long: 1, default: 0) && _Generic(sizeof v, size: 1, default: 0), \"\"); int main(void) { return 0; }" 0
#guard inRun "int main(void) { double d; const char *p[2]; _Static_assert(_Generic(d, float: 0, double: 1, long double: 0), \"\"); _Static_assert(_Generic(p[0], char *: 0, const char *: 1), \"\"); _Static_assert(_Generic(p, const char **: 1, default: 0), \"\"); return 0; }" 0
#guard inRun "long l; int a[_Generic(l, int: 2, long: 5)]; enum { A = _Generic(l, long: 'c', default: 0) + 1, B = _Generic(l, int: 1, default: _Generic(A, int: 7L, long: 8)) }; int main(void) { return (int)(sizeof a / sizeof *a) * 100 + (A == 'd') * 10 + B; }" 517
#guard inRun "struct s { int f; unsigned char g[2]; } v; int main(void) { struct s *p = &v; enum { K = _Generic(p->g[1], unsigned char: 3, default: 0) + (int)sizeof _Generic(p->f, int: 1L, default: 0) }; return K; }" 11
-- the value 0, and an association that is no constant (§6.6p6)
#guard bothReject "_Static_assert(_Generic(1L, int: 1, default: 0), \"\"); int main(void) { return 0; }"
#guard bothReject "int x; _Static_assert(_Generic(1, int: x, default: 1), \"\"); int main(void) { return 0; }"
-- not of the fragment here: another controlling expression, an association that is not
-- taken and no constant, and more than `genDepth` nested ones
#guard outRun "_Static_assert(_Generic((double)1, double: 1, default: 0), \"\"); int main(void) { return 0; }" 0
#guard outRun "short s; _Static_assert(_Generic(s + 1, int: 1, default: 0), \"\"); int main(void) { return 0; }" 0
#guard outRun "volatile int v; _Static_assert(_Generic(v, int: 1, default: 0), \"\"); int main(void) { return 0; }" 0
#guard outRun "int x; _Static_assert(_Generic(1, int: 1, default: x), \"\"); int main(void) { return 0; }" 0
#guard outRun "_Static_assert(_Generic(1, int: _Generic(1, int: _Generic(1, int: _Generic(1, int: _Generic(1, int: 1))))), \"\"); int main(void) { return 0; }" 0
#guard coreRun "struct t; int main(void) { return _Generic(1, struct t: 1, default: 2); }" == none

/-! ### Alignment specifiers of objects with static storage duration (§6.7.5) -/

/-- The objects of a unit that `lunit` reads, with the alignment that their
declarations ask for. -/
def alignsOf (src : String) : Option (List (String × Nat)) :=
  (lunitIn (fun _ => default) src).map fun r => r.2.map fun o => (o.name, o.align)

#guard alignsOf "_Alignas(16) char a[3]; static _Alignas(8) _Alignas(int) char b; _Alignas(0) int c; char d; int main(void) { return 0; }"
  == some [("a", 16), ("b", 8), ("c", 0), ("d", 0)]
#guard alignsOf "enum { N = 8 }; typedef double D; _Alignas(N * 2) char a[] = {1, 2}; const _Alignas(D) char b = 1; int main(void) { return 0; }"
  == some [("a", 16), ("b", 8)]
#guard (alignsOf "int main(void) { static _Alignas(16) char b[2] = {1}; static const _Alignas(long) short s; { static char b; } return 0; }").map
  (·.map (·.2)) == some [16, 8, 0]
-- the object is at an address of that alignment, for its address too, and of
-- the size of its type
def alignIn : List (String × Int) := [
  ("char p; _Alignas(16) char a[3] = {1, 2, 3}; char q; int main(void) { return (int)((unsigned long)a % 16) + a[2] + sizeof a; }", 6),
  ("char p = 1; static _Alignas(8) char a; char *q = &a; int main(void) { *q = 3; return (int)((unsigned long)&a % 8) + a; }", 3),
  ("int f(void) { static char p = 1; static _Alignas(16) char n = 4; n++; return (int)((unsigned long)&n % 16) + n + p; } int main(void) { f(); return f(); }", 7),
  ("struct s { char c[2]; }; _Alignas(8) struct s a[2] = {{{1, 2}}, {{3, 4}}}; int main(void) { return a[1].c[1] + sizeof a; }", 8),
  -- a declaration of a type with a tag in the block
  ("int main(void) { static _Alignas(8) struct s { char c; } a = {5}; struct s b = a; return b.c + (int)((unsigned long)&a % 8); }", 5),
  -- an object so aligned may be accessed as one of a stricter type (§6.3.2.3p7)
  ("_Alignas(8) char a[8]; int main(void) { return (long *)(void *)a == 0; }", 0),
  ("_Alignas(8) char a[8]; long *p = (long *)(void *)a; int main(void) { return p == 0; }", 0)]
#guard alignIn.all fun p => (lunitOf p.1).isSome && coreRun p.1 == some p.2
-- without the alignment that conversion may be undefined, so it is no
-- constant of the fragment
#guard lunitOf "char a[8]; long *p = (long *)(void *)a; int main(void) { return p == 0; }" == none
-- the memory of the start-up is that of the surface semantics: an object of
-- 3 bytes, at a multiple of 16
#guard (allocObjs dm [{ name := "a", ty := .array (.int .char) 3, init := none, σ := { ids := fun _ => none }, align := 16 }]
  ((Mem.empty 64).alloc .object 1 1 false []).get!.1).map (fun m => (m.allocs.getLast?.map fun a => (a.base % 16, a.size))) == some (some (0, 3))
-- several declarations of the object (§6.7.5p7): the same alignment or none,
-- and one on each that is a definition
#guard alignsOf "_Alignas(8) char a; extern char a; extern _Alignas(8) char a; int main(void) { return a; }" == some [("a", 8)]
#guard alignsOf "extern char b[]; extern _Alignas(8) char b[]; _Alignas(8) char b[3] = {2}; int main(void) { return b[0]; }" == some [("b", 8)]
#guard alignsOf "_Alignas(8) char c; _Alignas(8) char c = 1; int main(void) { return c; }" == some [("c", 8)]
#guard coreRun "extern _Alignas(8) char a; _Alignas(8) char a = 2; int main(void) { return a; }" == some 2
#guard [
  "char a; _Alignas(8) char a; int main(void) { return a; }",
  "_Alignas(8) char a; char a = 1; int main(void) { return a; }",
  "extern _Alignas(8) char a; char a; int main(void) { return a; }",
  "char a = 1; extern _Alignas(8) char a; int main(void) { return a; }",
  "_Alignas(8) char a; extern _Alignas(4) char a; int main(void) { return a; }",
  "_Alignas(8) char a; _Alignas(0) char a; int main(void) { return a; }"].all fun p => lunitOf p == none
-- outside: an automatic array whose size its initializer gives, a type
-- defined in the declaration at file scope
def alignOut : List (String × Int) := [
  ("int main(void) { _Alignas(8) char a[] = {3}; return a[0]; }", 3),
  ("_Alignas(8) struct s { char c; } a = {4}; int main(void) { return a.c; }", 4)]
#guard alignOut.all fun p => lunitOf p.1 == none && coreRun p.1 == some p.2
-- `static` behind it (§6.7.2p2, `Ast.orderUnit`)
#guard let src := "int main(void) { _Alignas(8) static char a = 3; return a; }"
  lunitOf src == some ["main"] && coreRun src == some 3
-- an alignment that is none, or less than the type needs (§6.7.5p3, p4), a
-- function, a typedef name, `register` (§6.7.5p2)
#guard bothReject "_Alignas(3) char a; int main(void) { return 0; }"
#guard bothReject "_Alignas(2) int a; int main(void) { return 0; }"
#guard bothReject "_Alignas(4) long a[2]; int main(void) { return 0; }"
#guard bothReject "_Alignas(1) int a[] = {1}; int main(void) { return 0; }"
#guard bothReject "int main(void) { static _Alignas(2) int a; return 0; }"
#guard bothReject "int main(void) { static _Alignas(24) char a; return 0; }"
#guard bothReject "static _Alignas(8) int f(void); int main(void) { return 0; }"
#guard bothReject "int main(void) { typedef _Alignas(8) char t; return 0; }"
#guard bothReject "char c; _Alignas(c) char a; int main(void) { return 0; }"

-- automatic objects with alignment specifiers (§6.7.5): their storage is of a type of its own if the
-- alignment is stricter than the type's, and what the declaration does is the same
#guard inRun "int main(void) { _Alignas(16) char b[16]; b[0] = 7; return b[0]; }" 7
#guard inRun "int main(void) { char p = 1; _Alignas(16) char b = 2; const _Alignas(8) _Alignas(int) short c = 3; _Alignas(0) int d = 4; _Alignas(int) int e; e = 5; return (int)((unsigned long)&b % 16 + (unsigned long)&c % 8 + sizeof b + sizeof c) + p + b + c + d + e; }" 18
#guard inRun "int main(void) { int s = 0; for (int i = 0; i < 3; i++) { _Alignas(16) int w[2] = { i }; struct t { char x; } t = { 1 }; _Alignas(8) struct t u = t; s += w[0] + w[1] + u.x + (int)((unsigned long)w % 16 + (unsigned long)&u % 8); } return s; }" 6
#guard inRun "int main(void) { goto in; { _Alignas(16) char x = 9; in: x = 4; return x + (int)((unsigned long)&x % 16); } }" 4
-- the object of a compound literal
#guard inRun "int f(char *p) { return (int)((unsigned long)p % 16) + *p; } int main(void) { char c = 1; for (int i = 0; i < 2; i++) c += f((_Alignas(16) char[2]){ 5 }); return c; }" 11
-- several declarators, where the operand means the same after each
#guard inRun "enum { A = 8 }; int main(void) { _Alignas(A) char a = 1, b = 2, *c = &b; return a + *c + (int)((unsigned long)&b % 8); }" 3
#guard elabOk "int main(void) { enum { A = 8 }; { _Alignas(A) char a = 1, A = 2; return a + A; } }"
#guard lunitOf "int main(void) { enum { A = 8 }; { _Alignas(A) char a = 1, A = 2; return a + A; } }" == none
-- the object that has no value yet is indeterminate where the declaration is reached
#guard coreRun "int main(void) { _Alignas(16) int x; return x; }" == none
#guard bothReject "int main(void) { _Alignas(2) int x = 1; return x; }"
#guard bothReject "int main(void) { _Alignas(8) int f(void); return 1; }"

/-! ### Functions with a variable number of arguments (§6.5.2.2p6, p7, §6.9.1p8, §7.16) -/

mutual
/-- A call of a function of `fs` in the surface semantics, for bodies of
declarations of objects without an initializer, expression statements and a
last `return` with a value: what `LCall` says of them, computed. The depth of
the calls is at most the first argument. -/
def surfCall (fs : List (String × LFun)) : Nat → String → List SV → Mem → Except Err (Option SV × Mem)
  | 0, _, _, _ => .error (.ub .missingReturn)
  | n + 1, g, vs, m =>
    match fs.lookup g with
    | none => .error (.ub .notAFunction)
    | some f =>
      let tys := f.params.map (·.2)
      match lalloc dm f.σ.tags m tys with
      | none => .error (.ub .missingReturn)
      | some (m, ps) =>
        match lstores dm f.σ tys ps vs m with
        | .error u => .error (.ub u)
        | .ok m => surfItems fs n (f.env (LProg.ofList fs 0).sigs (surfCall fs n) ps fun _ _ => none) m f.body
/-- The items of such a body, in the scope `σ`. -/
def surfItems (fs : List (String × LFun)) (n : Nat) (σ : PEnv) (m : Mem) :
    List Ast.BlockItem → Except Err (Option SV × Mem)
  | [] => .ok (none, m)
  | .stmt _ (.expr (some e)) :: rest =>
    match qdisc dm σ m e with
    | .ok (_, m, _) => surfItems fs n σ m rest
    | .error u => .error u
  | .stmt _ (.return (some e)) :: _ => (qval dm σ m e).map fun r => (some r.1, r.2.1)
  | .decl _ d :: rest =>
    match ldecl (lsizeT dm σ) σ.stags σ.tds d with
    | some (x, t, c, none) =>
      match lalloc dm σ.tags m [t] with
      | some (m, [p]) => surfItems fs n (σ.bind x (.obj t c p)) m rest
      | _ => .error (.ub .missingReturn)
    | _ => .error (.ub .missingReturn)
  | _ :: _ => .error (.ub .missingReturn)
end

/-- The value that `main` of a source text returns by the surface semantics
(`surfCall`), or whether its behaviour is undefined; and what the
interpreter says of the core program. -/
def vaBoth (src : String) : Option (Except Bool Int) × Option Int :=
  let src := "#include <stdarg.h>\n" ++ src
  ((lunitIn (fun _ => default) src).map fun r =>
      match (r.1.map (·.1)).foldl (fun (o : Option (Mem × Nat)) g =>
          o.bind fun (m, k) => (m.alloc (.function g) 1 1 false []).map fun r => (r.1, k + 1))
          (some (Mem.empty 64, 0)) with
      | none => .error false
      | some (m, _) => match surfCall r.1 16 "main" [] m with
        | .ok (some v, _) => .ok v.toInt
        | .ok (none, _) => .error false
        | .error (.ub _) => .error true
        | .error .unseq => .error true
        | .error _ => .error false,
    coreRun src)

/-- `sum(n, …)` of `n` arguments of type `int`, by recursion, and functions
that read some arguments. -/
def vaDs : String := "
  int vsum(int n, va_list ap) { int x; x = n ? va_arg(ap, int) : 0; return n ? x + 10 * vsum(n - 1, ap) : 0; }
  int sum(int n, ...) { va_list ap; va_start(ap, n); return vsum(n, ap); }
  int one(int n, ...) { va_list ap; int r; va_start(ap, n); r = va_arg(ap, int); va_end(ap); return r; }
  long lon(int n, ...) { va_list ap; long r; va_start(ap, n); r = va_arg(ap, long); va_end(ap); return r; }
  int cpy(int n, ...) { va_list ap, aq; int r; va_start(ap, n); r = va_arg(ap, int); va_copy(aq, ap);
    r = r * 10 + va_arg(ap, int); r = r * 10 + va_arg(aq, int); r = r * 10 + va_arg(ap, int); va_end(aq); va_end(ap); return r; }
  int two(va_list *ap) { return va_arg(*ap, int); }
  int ptr(int n, ...) { va_list ap; int r; va_start(ap, n); r = two(&ap); r = r * 10 + two(&ap); va_end(ap); return r; }
  int mix(const char *f, ...) { va_list ap; int r; va_start(ap, f); r = va_arg(ap, unsigned); r = r * 10 + *va_arg(ap, char *);
    r = r * 10 + (int)va_arg(ap, unsigned long long); r = r * 10 + *(int *)va_arg(ap, void *); va_end(ap); return r; }
  int non(int n, ...) { return n; }
  void inc(int *p, ...) { ++*p; } "

/-- Programs of the fragment whose value both semantics give. -/
def vaIn : List (String × Int) := [
  ("int main(void) { return sum(3, 1, 2, 3); }", 321),
  ("int main(void) { return sum(9, 1, 1, 1, 1, 1, 1, 1, 1, 1); }", 111111111),
  ("int main(void) { return sum(0) + non(4) + non(4, 5, \"x\"); }", 8),
  -- the default argument promotions, of a bit-field too
  ("int main(void) { signed char c; unsigned short s; c = -3; s = 65535; return one(0, c) + one(1, s, 9); }", 65532),
  ("int main(void) { char c; _Bool b; c = 'a'; b = 7; return one(0, c) + one(0, b); }", 98),
  -- a list copied, and one reached through a pointer to it
  ("int main(void) { return cpy(0, 1, 2, 3); }", 1223),
  ("int main(void) { return ptr(0, 4, 5); }", 45),
  -- the exceptions of §7.16.1.1p2: `unsigned` for an `int`, `char *` for a
  -- `void *`, and the reverse
  ("int main(void) { int v; char c; v = 7; c = 2; return mix(\"\", 1, (void *)&c, 3LL, (void *)&v); }", 1237),
  -- calls in the arguments, each with an object of its own for its arguments
  ("int main(void) { return sum(2, sum(2, 1, 2), sum(1, sum(1, 5))); }", 71),
  ("int main(void) { int i; i = 1; return sum(++i, 4, 5); }", 54),
  ("int main(void) { int i; i = 1; inc(&i); inc(&i, i, 2, 3); return i; }", 3),
  -- declared before it is defined
  ("int late(int, ...); int main(void) { return late(1, 2, 3); } int late(int n, ...) { va_list ap; int r; va_start(ap, n); r = va_arg(ap, int); va_end(ap); return n + r; }", 3)]
#guard vaIn.all fun p => match vaBoth (vaDs ++ p.1) with
  | (some (.ok v), some w) => v == p.2 && w == p.2
  | _ => false

/-- Programs of the fragment whose behaviour is undefined, in the surface
semantics; the core program gives a value (`some`) or is undefined too. -/
def vaUb : List (String × Option Int) := [
  -- no next argument, and none at all (§7.16.1.1p2)
  ("int main(void) { return cpy(0, 1); }", none),
  ("int main(void) { return one(0); }", none),
  ("int main(void) { return sum(3, 1, 2); }", none),
  -- another type than that of the argument (§7.16.1.1p2)
  ("int main(void) { return (int)lon(0, 1); }", none),
  -- a list that was not started
  ("int f(int n, ...) { va_list ap; return va_arg(ap, int); } int main(void) { return f(0, 1); }", none),
  -- the evaluations of the arguments are unsequenced (§6.5p2, §6.5.2.2p10)
  ("int f(int n, va_list ap) { return va_arg(ap, int) + va_arg(ap, int); } int g(int n, ...) { va_list ap; va_start(ap, n); return f(n, ap); } int main(void) { return g(0, 1, 2); }", some 3),
  ("int main(void) { int i; i = 1; return sum(2, i, ++i); }", some 21),
  ("int main(void) { int i; i = 1; return sum(i++, i); }", some 2),
  ("struct w3 { int a[3]; }; int f(int n, ...) { return n; } int main(void) { struct w3 x = {{1, 2, 3}}, y = {{4}}; return f(0, x = y, x); }", some 0),
  ("struct w3 { int a[3]; }; int f(int n, ...) { return n; } int main(void) { struct w3 x = {{1, 2, 3}}; return f(0, x, x.a[2] = 1); }", some 0),
  -- a function that is defined with an ellipsis, called through a pointer to
  -- a function without one (§6.5.2.2p9)
  ("typedef int (*fp)(int, int); int main(void) { fp p; p = (fp)one; return p(0, 1); }", none)]
#guard vaUb.all fun p => match vaBoth (vaDs ++ p.1) with
  | (some (.error true), w) => w == p.2
  | _ => false

/-- Calls of functions without a prototype whose arguments have the signed or the unsigned type that corresponds
to the one of the parameter: the value, where both types have it, or `none`, where the call is undefined (§6.5.2.2p6). -/
def oldSigns : List (String × Option Int) := [
  ("int f(u) unsigned u; { return u == 7; } int main(void) { return f(7); }", some 1),
  ("int f(u) unsigned u; { return u == 2147483647; } int main(void) { return f(2147483647); }", some 1),
  ("int f(u) unsigned u; { return 1; } int main(void) { int i; i = -1; return f(i); }", none),
  ("int f(n) int n; { return n; } int main(void) { return f(5u); }", some 5),
  ("int f(n) int n; { return 1; } int main(void) { return f(2147483648u); }", none),
  ("int f(n) long n; { return n == 2147483648; } int main(void) { return f(2147483648ul); }", some 1),
  ("int f(n) unsigned long long n; { return 1; } int main(void) { long long i; i = -5; return f(i); }", none),
  -- types of lower rank than `int`: the promoted types count, and the value is then converted (§6.9.1p10)
  ("int f(c) unsigned char c; { return c; } int main(void) { return f(300u); }", some 44),
  ("int f(u) unsigned u; { return u; } int main(void) { signed char c; c = 9; return f(c); }", some 9),
  ("int f(u) unsigned u; { return 1; } int main(void) { signed char c; c = -9; return f(c); }", none)]
#guard oldSigns.all fun p => match vaBoth p.1, p.2 with
  | (some (.ok v), some w), some x => v == x && w == x
  | (some (.error true), none), none => true
  | _, _ => false
-- with a prototype such an argument is converted (§6.5.2.2p7)
#guard inRun "int f(unsigned u) { return u == 4294967295u; } int main(void) { return f(-1); }" 1

-- a call through a pointer to a function with an ellipsis, and a declarator of one
#guard inRun "int f(int n, ...) { return n; } int main(void) { return (&f)(4, 1); }" 4
#guard inRun "int f(int n, ...) { return n; } int main(void) { int (*p)(int, ...) = f; return p(4, 1); }" 4
-- more than seven parameters before the ellipsis: the last ones in a structure (`Ast.packUnit`)
#guard inRun "#include <stdarg.h>\nint f(int a, int b, int c, int d, int e, int g, int h, int i, ...) { va_list ap; va_start(ap, i); return va_arg(ap, int) + i; } int main(void) { return f(1, 2, 3, 4, 5, 6, 7, 8, 9); }" 17
#guard inRun "int f(int a, int b, int c, int d, int e, int g, int h, int i, ...) { return h * i; } int main(void) { return f(1, 2, 3, 4, 5, 6, 7, 8); }" 56
#guard inRun "int f(int, int, int, int, int, int, int, int, int, ...); int main(void) { return f(1, 2, 3, 4, 5, 6, 7, 8, 9, 1, 2, 3); } int f(int a, int b, int c, int d, int e, int g, int h, int i, int j, ...) { return 10 * h + j - i; }" 71
-- outside: a store in an argument for the structure, whose initializers are sequenced (§6.7.9p23), and a function of which
-- the address is taken; rejected: too few arguments (§6.5.2.2p2), a declaration without the ellipsis (§6.7.6.3p15)
#guard let src := "int f(int a, int b, int c, int d, int e, int g, int h, int i, ...) { return h * i; } int main(void) { int k = 7; return f(1, 2, 3, 4, 5, 6, k++, 8, 1); }"
  lunitOf src == none && coreRunF src == some 56
#guard let src := "int f(int a, int b, int c, int d, int e, int g, int h, int i, ...) { return h * i; } int main(void) { int (*p)(int, int, int, int, int, int, int, int, ...) = f; return p(1, 2, 3, 4, 5, 6, 7, 8, 1); }"
  lunitOf src == none && coreRunF src == some 56
#guard bothReject "int f(int a, int b, int c, int d, int e, int g, int h, int i, ...) { return h; } int main(void) { return f(1, 2, 3, 4, 5, 6, 7); }"
#guard bothReject "int f(int a, int b, int c, int d, int e, int g, int h, int i); int f(int a, int b, int c, int d, int e, int g, int h, int i, ...) { return h; } int main(void) { return f(1, 2, 3, 4, 5, 6, 7, 8); }"
-- arguments that take more than eight bytes (`Ast.Rets.wideSize`)
#guard inRun "#include <stdarg.h>\nstruct s { int a[3]; }; int f(int n, ...) { va_list ap; struct s r; va_start(ap, n); r = va_arg(ap, struct s); va_end(ap); return r.a[2]; } int main(void) { struct s x = {{1, 2, 3}}; return f(0, x); }" 3
#guard inRun "#include <stdarg.h>\nint f(int n, ...) { va_list ap; int a; va_start(ap, n); a = va_arg(ap, int); return (int)va_arg(ap, long double) + a * n; } int main(void) { long double x = 3; return f(4, 1, x + 2.0L); }" 9
-- outside: an argument whose size takes more to say than an lvalue or a type name
def vaOut : List (String × Int) := [
  ("struct s { int a[3]; }; struct t { struct s m; }; struct t g(void) { struct t r = {{{1, 2, 3}}}; return r; } struct t *h(void) { static struct t u; return &u; } int f(int n, ...) { return n; } int main(void) { return f(4, h()->m); }", 4)]
#guard vaOut.all fun p => lunitOf ("#include <stdarg.h>\n" ++ p.1) == none &&
  coreRunF ("#include <stdarg.h>\n" ++ p.1) == some p.2
-- a function that is declared again where it is called (`Ast.hoistUnit`)
#guard let src := "int f(int n, ...) { return n; } int main(void) { int f(int, ...); return f(4, 1); }"
  (lunitOf src).isSome && coreRunF src == some 4
-- arguments of eight bytes that are no integers or pointers
#guard (lunitOf "union u { int i; }; struct s { short a; char b; }; int f(int n, ...); int main(void) { struct s x = {1, 2}; union u y = {3}; return f(1, x, y, 1.0f, 2.0); } int f(int n, ...) { return n; }").isSome
#guard lunitOf "int f(int a, char *b, ...); int f(int a, char *b, ...) { return a; } int main(void) { return f(1, 0) + f(1, 0, 0); }" == some ["f", "main"]
-- fewer arguments than parameters (§6.5.2.2p2)
#guard bothReject "int f(int n, ...) { return n; } int main(void) { return f(); }"
#guard bothReject "int f(int n, int m, ...) { return n; } int main(void) { return f(1); }"
-- a type with an ellipsis is not compatible with one without (§6.7.6.3p15)
#guard bothReject "int f(int n, ...); int f(int n) { return n; } int main(void) { return f(1); }"
#guard bothReject "int f(int n); int f(int n, ...) { return n; } int main(void) { return f(1); }"
#guard bothReject "int f(int n, ...); int f(int n, void *p) { return n; } int main(void) { return f(1, 0); }"
#guard bothReject "int f(int n, ...); int f(long n, ...) { return n; } int main(void) { return f(1, 0); }"
#guard bothReject "int f(int n, ...) { return n; } int main(void) { int (*p)(int) = f; return p(1); }"
-- an argument of type `void` (§6.5.2.2p4), `void` before an ellipsis (§6.7.6.3p10)
#guard bothReject "void g(void) { } int f(int n, ...) { return n; } int main(void) { return f(1, g()); }"
#guard bothReject "int f(void, ...) { return 0; } int main(void) { return 0; }"
-- `va_start` in a function without an ellipsis (§7.16.1.4p1)
#guard bothReject "#include <stdarg.h>\nint f(int n) { va_list ap; va_start(ap, n); return n; } int main(void) { return f(1); }"

/-! ### `__func__` (§6.4.2.2), `restrict` (§6.7.3p8), void expressions, tags that a
declaration declares by naming them (§6.7.2.3p8), constants of comparisons -/

/-- How many objects for addresses (`Ast.keepDecls`) each function of a source text
gets. -/
def keptOf (src : String) : List Nat :=
  match Id.run (safecc.Front.parseFile Target.rv64 (fun _ => (none : Option String)) "main.c"
      (src ++ "\n")) with
  | .ok tu => (Ast.keepUnit tu).filterMap fun
    | .fn _ _ _ _ body => some (body.filter fun
      | .decl _ (.decl _ [⟨d, _⟩]) => (d.name?.map Elab.isKeptName).getD false
      | _ => false).length
    | .decl .. => none
  | .error _ => []

-- elements of the arrays in the value of a call (§6.5.2.2p5, §6.2.4p8), and members of the
-- value of a call through a pointer: an object, an element, a member (§6.5.2.2p1)
def valUnit (s : String) : String :=
  "struct in { short h; int b[2]; }; struct s { int x; struct in i[2]; int a[3], m[2][2]; }; typedef struct s (*mf)(int); struct o { mf f; }; struct q { int f; int a[3]; }; static struct s mk(int n) { struct s r = {n, {{2,{3,4}}}, {n,5,6}, {{1,2},{3,4}}}; return r; } static int g(const int *p) { return p[1]; } int main(void) { struct o o = { mk }; mf t[2] = { mk, mk }; int i = 1; (void)o; (void)t; " ++ s ++ " }"
#guard inRun (valUnit "return mk(4).a[i] + *mk(7).a;") 12
#guard inRun (valUnit "return mk(4).m[1][1] * 100 + *mk(4).m[1] * 10 + **mk(4).m;") 431
#guard inRun (valUnit "return mk(4).i[1].b[0] * 10 + mk(4).i[0].b[i];") 4
#guard inRun (valUnit "struct in v = mk(4).i[0]; return v.b[1];") 4
#guard inRun (valUnit "return sizeof mk(4).a / sizeof mk(4).a[0];") 3
#guard inRun (valUnit "return t[1](5).a[0] + o.f(3).a[1] + (&o)->f(2).x;") 12
#guard inRun (valUnit "return (*t)(5).a[0] + (**t)(6).x;") 11
-- the scopes of the names (§6.2.1p4)
#guard inRun (valUnit "{ enum { mk = 2 }; return t[0](4).a[1] + mk; }") 7
#guard inRun (valUnit "{ mf mk = t[0]; return mk(9).a[0]; }") 9
-- the object of the value is there until the full expression ends, and to modify it
-- is undefined (§6.2.4p8): outside the fragment, where the array is not only read; so
-- are the values that no call gives, and a type whose tag is declared again
#guard outRun (valUnit "return *&mk(4).a[1];") 5
#guard outRun (valUnit "return mk(4).a[1]++;") 5
#guard outRun (valUnit "return (mk(4).a[1] += 2);") 7
#guard outRun (valUnit "mk(4).a[1] = 3; return i;") 1
#guard outRun (valUnit "int *p = mk(4).a; return p != 0;") 1
#guard outRun (valUnit "return g(mk(4).a);") 5
#guard outRun (valUnit "return g(mk(4).m[1]);") 4
#guard outRun (valUnit "int *p = mk(4).i[0].b; return p != 0;") 1
#guard outRun (valUnit "struct s u, v; v.a[1] = 8; return (u = v).a[1];") 8
#guard outRun (valUnit "{ struct s { int a; } z = {1}; return mk(4).a[1] + z.a; }") 6

-- access to a flexible array member (§6.7.2.1p18): an array of unknown size
-- (`flexTy`), whose elements are as many as fit in the object that is accessed
#guard inRun "struct S { char c; short a[]; }; union B { struct S s; char raw[16]; } b; int main(void) { struct S *p = &b.s; p->c = 3; for (int i = 0; i < p->c; i++) p->a[i] = i + 5; int r = p->a[0] * 100 + *(b.s.a + 2) * 10 + (int)((char *)p->a - b.raw); return r + _Generic(p->a, short *: 1, default: 0) + (int)sizeof p->a[0]; }" 575
#guard inRun "struct E { int k; double d; }; struct S { int n; struct E e[]; }; static union { struct S s; double room[8]; } b; static int sum(const struct S *p) { int r = 0; for (int i = 0; i < p->n; i++) r += p->e[i].k + (int)p->e[i].d; return r; } int main(void) { b.s.n = 2; b.s.e[1].k = 4; b.s.e[1].d = 2.5; (*b.s.e).k = 7; struct S t = b.s; return sum(&b.s) * 10 + t.n; }" 132
-- its offset (§7.19p3), aligned as its elements are
#guard inRun "#include <stddef.h>\nstruct s { int n; char c; short f[]; }; char z[offsetof(struct s, f)]; _Static_assert(offsetof(struct s, f) == 6 && sizeof(struct s) == 8, \"\"); int main(void) { return sizeof z; }" 6
-- an element past the object is none (§6.5.6p8), and the elements of a `const`
-- structure are `const` (§6.5.2.3p3)
#guard (lunitOf "struct S { char c; short a[]; }; union B { struct S s; char raw[16]; } b; int main(void) { return b.s.a[7]; }").isSome && coreRunF "struct S { char c; short a[]; }; union B { struct S s; char raw[16]; } b; int main(void) { return b.s.a[7]; }" == none
#guard bothReject "struct S { char c; short a[]; }; union B { struct S s; char raw[16]; } b; int main(void) { const struct S *p = &b.s; p->a[1] = 2; return 0; }"
-- its size is not known (§6.5.3.4p1), and a pointer to it is not of the fragment
#guard bothReject "struct S { int n; int a[]; }; struct S g; int main(void) { return sizeof g.a; }"
#guard outRun "struct S { int n; int a[]; }; struct S g; int main(void) { return &g.a != 0; }" 1

-- `_Thread_local` (`Ast.threadUnit`): as an object of static storage duration
#guard inRun "_Thread_local int x = 3; extern _Thread_local int x; int main(void) { static _Thread_local int n = 4; int *p = &x; ++*p; return x * 10 + n++; }" 44
#guard inRun "static _Thread_local struct { int a, b[2]; } t = { 1, { 2, 3 } }; static unsigned long n = sizeof t.b; int main(void) { return t.b[1] * 10 + (n == 8); }" 31
-- the unit stays as it is where a constraint may not hold (§6.7.1p3, §6.7.9p4)
#guard lunitOf "_Thread_local int t; int *p = &t; int main(void) { return 0; }" == none
#guard lunitOf "_Thread_local int t; extern int t; int main(void) { return 0; }" == none
#guard lunitOf "typedef int F(void); _Thread_local F f; int main(void) { return 0; }" == none
-- declarations with `extern` in inner blocks (`Ast.linkScope`)
#guard inRun "int main(void) { int r = 0; { extern int later; r += ++later; } if (r) { extern int later; r += later; } return r; } int later = 5;" 12
#guard lunitOf "int main(void) { { extern int later; later++; } return later; } int later;" == none

-- the array of the function's name, with the null character
#guard inRun "int name(void) { return (int)sizeof __func__ * 10 + (__func__[0] == 'n' && __func__[3] == 'e' && !__func__[4]); } int main(void) { return name(); }" 51
#guard inRun "int main(void) { return (int)sizeof(__func__) + __func__[1]; }" 102
-- also where only a type name, a declarator, an assertion or a designator
-- mentions it
#guard coreRunF "int main(void) { int a[sizeof __func__]; return (int)sizeof a + (int)sizeof(char[sizeof __func__ * 2]); }" == some 30
#guard inRun "int main(void) { _Static_assert(sizeof __func__ == 5, \"\"); return 3; }" 3
#guard coreRunF "int main(void) { int a[8] = { [sizeof __func__] = 6 }; enum { E = sizeof(__func__) }; struct { char c[sizeof __func__]; } s; return a[5] * 100 + E * 10 + (int)sizeof s; }" == some 655
-- each function has its own; one object for all calls (`static`)
#guard inRun "const char *f(void) { return __func__; } const char *gg(void) { return __func__; } int main(void) { return (f() == f()) * 100 + (f() != gg()) * 10 + (f()[1] == 0) + gg()[1] - 'g'; }" 111
-- in a nested block, in an initializer, also of static storage duration, in the
-- size of an array, as an operand of `&`
#guard inRun "int main(void) { { const char *p = __func__; for (int i = 0; i < 1; i++) { static const char *const q = __func__; if (p != q) return 1; } } return 0; }" 0
#guard inRun "int main(void) { char a[sizeof __func__]; const char (*p)[5] = &__func__; return (int)sizeof a + (*p)[0]; }" 114
#guard inRun "int main(void) { switch (__func__[0]) { case 'm': return 4; } return 0; }" 4
#guard coreRun "int main(void) { _Static_assert(sizeof __func__ == 5, \"\"); return 3; }" == some 3
-- a function that returns a pointer to a function, and one with parameters
#guard inRun "int one(void) { return 1; } int (*pick(int k))(void) { return __func__[k] == 'c' ? one : 0; } int main(void) { return pick(2)(); }" 1
#guard inRun "int nth(const char *s, int i) { return s[i]; } int f(int i, ...) { return nth(__func__, i); } int main(void) { return f(0, 1, 2); }" 102
-- a literal with the same characters is another array, or not (§6.4.5p7), and
-- has the same characters
#guard inRun "int main(void) { const char *s = \"main\"; int i = 0; while (s[i] && s[i] == __func__[i]) i++; return i; }" 4
-- it is `const` (§6.4.2.2p1): a constraint violation, and undefined (§6.7.3p6)
#guard bothReject "int main(void) { __func__[0] = 1; return 0; }"
#guard bothReject "int main(void) { char *p = __func__; return 0; }"
#guard coreRun "int main(void) { char *p = (char *)__func__; p[0] = 1; return 0; }" == none
-- not outside the body of a function (§6.4.2.2p1: after the opening brace)
#guard bothReject "const char *p = __func__; int main(void) { return 0; }"
#guard bothReject "int f(int a[sizeof __func__]) { return 0; } int main(void) { return 0; }"
#guard bothReject "int main(void) { return __FUNCTION__[0]; }"
-- a program does not declare it (§7.1.3p1, p2)
#guard bothReject "int main(void) { int __func__ = 1; return __func__; }"
#guard bothReject "int main(void) { { char __func__[2]; } return __func__[0]; }"
#guard bothReject "int __func__; int main(void) { return 0; }"
#guard bothReject "int f(int __func__) { return 1; } int main(void) { return 0; }"
#guard bothReject "enum { __func__ }; int main(void) { return 0; }"
#guard bothReject "typedef int __func__; int main(void) { return 0; }"
-- a function that does not mention it has no such object
#guard lobjsOf "int f(void) { return __func__[0]; } int main(void) { return f(); }" == some [("__func__.0", true)]
#guard lobjsOf "int f(void) { return 1; } int main(void) { return f(); }" == some []

-- `restrict` on the pointers of parameters, objects, members, type names and
-- typedef names, of definitions and of other declarations
#guard inRun "void *cp(void *restrict d, const void *restrict s, unsigned long n) { char *restrict p = d; const char *restrict q = s; while (n--) *p++ = *q++; return d; } int main(void) { int a[2] = {3, 4}, b[2]; cp(b, a, sizeof a); return b[0] * 10 + b[1]; }" 34
#guard inRun "int f(int *restrict); int f(int *const restrict p) { return *p; } int x = 5; int *restrict g = &x; struct s { int *restrict m; }; typedef int *restrict ip; int main(void) { struct s t = {g}; ip q = t.m; return f((int *restrict)q); }" 5
#guard inRun "int sum(int n, int a[restrict static 1], int b[const restrict]) { int t = 0; for (int i = 0; i < n; i++) t += a[i] * b[i]; return t; } int main(void) { int a[2] = {1, 2}, b[2] = {3, 4}; return sum(2, a, b); }" 11
#guard inRun "int f(int *restrict restrict *restrict p) { return **p; } int main(void) { int x = 3, *q = &x; return f(&q); }" 3
-- a program that breaks the promise (§6.7.3.1p4) has the meaning it has without
#guard inRun "int f(int *restrict p, int *restrict q) { *p = 1; *q = 2; return *p; } int main(void) { int x; return f(&x, &x); }" 2
-- a type with `...` differs from one with a parameter `void *restrict`
#guard bothReject "int f(int n, ...); int f(int n, void *restrict p) { return n; } int main(void) { return f(1, 0); }"
#guard bothReject "int f(int *restrict p) { p = 0; return *p; } int f(int *p) { return 0; } int main(void) { return 0; }"
-- not in the specifiers: `restrict` qualifies pointers only (§6.7.3p2)
#guard (lunitOf "int main(void) { restrict int x = 1; return x; }").isNone

/-- Whether an expression statement of a function body is of the fragment,
where `n`, `a` and `b` are objects of type `int`, `nop` and `set` functions
that return `void`, and `get` one that returns an `int`; and what the program
exits with, which returns `n * 100 + a * 10 + b`. -/
def voidSt (st : String) : Bool × Option Int :=
  let src := "int n, a, b; void nop(void) { n++; } void set(int *p, int v) { *p = v; n++; } int get(void) { n += 2; return 3; } int nov(int k) { if (k) return 1; } int main(void) { " ++
    st ++ " return n * 100 + a * 10 + b; }"
  ((lunitOf src).isSome, coreRunF src)

def voidSts : List (String × Int) := [
  -- a cast to `void`, or a call of a function that returns `void`, as either
  -- operand of the comma operator, and more than one
  ("(void)a, (void)b;", 0), ("(void)a, (void)b, (void)a, (void)n;", 0),
  ("a = 1, nop();", 110), ("nop(), nop();", 200), ("nop(), a = 1, nop(), b = 2, nop();", 312),
  ("(void)(a = 1), (void)(b = a + 1);", 12), ("((void)(a = 4), nop());", 140),
  ("(void)(nop(), (void)get());", 300), ("(void)((void)a, b = 7);", 7),
  -- from left to right, with a sequence point (§6.5.17p2)
  ("a = 1, set(&a, a + 1), set(&b, a * 3);", 226), ("a++, (void)a++, a++;", 30),
  -- in the clauses of `for`
  ("for (a = 5, nop(); a < 8; a++, nop()) b++;", 483),
  ("for (nop(); b < 2; (void)b, b++, nop()) ;", 302),
  -- the conditional operator with two operands of type `void` (§6.5.15p3, p5):
  -- one of them is evaluated (§6.5.15p4), as `assert` uses it
  ("a ? nop() : set(&b, 5);", 105), ("(a = 1) ? nop() : set(&b, 5);", 110),
  ("get() ? (void)0 : set(&b, 5);", 200), ("&a ? (void)(a = 1) : (void)(b = 1);", 10),
  ("0.5 ? nop() : (void)b;", 100), ("(b = 2) > 2 ? nop() : b ? (void)(a = 3) : nop();", 32),
  ("a++ ? nop() : (nop(), set(&a, a + 1));", 220),
  ("((void)0, a ? nop() : nop());", 100),
  -- the value of a call that has none is not used (§6.9.1p12)
  ("nop(), nov(0);", 100), ("(nov(0));", 0), ("a ? nop() : (void)nov(0);", 0)]
#guard voidSts.all fun p => voidSt p.1 == (true, some p.2)
-- a void expression has no value (§6.3.2.2p1): not one that is converted,
-- compared, assigned or tested
#guard ["a = nop();", "a = (nop(), nop());", "if ((a, nop())) ;", "a ? nop() : 1;", "a ? 1 : nop();",
    "(void)a + 1;", "nop() ? 1 : 2;", "a = (b ? nop() : nop());", "while ((void)a) ;", "return (nop(), nop());",
    "nop(), get(nop());", "!nop();", "(nop() ? nop() : nop());"].all fun st =>
  voidSt st == (false, none)
-- undefined in one of the operands
#guard ["(void)a, a = a++;", "a / b, nop();", "a ? nop() : (void)(a / b);", "(void)(a = nov(0)), nop();"].all fun st =>
  let r := voidSt st
  r.1 && (r.2 == none || st == "(void)a, a = a++;")

-- a member, an object, a typedef name and a function's type that name a tag
-- first, whose type is defined later or not at all
#guard inRun "struct t { int k; struct m *w; }; struct m { struct t *o; int v; }; int main(void) { struct t a; struct m b; a.w = &b; b.o = &a; b.v = 7; a.k = 1; return a.w->v * 10 + a.w->o->k; }" 71
#guard inRun "struct t { struct l { struct m *h; } q; union u *z; }; union u { int i; char c; }; struct m { int v; }; int main(void) { struct m x = {6}; union u y = {3}; struct t a = {{&x}, &y}; return a.q.h->v * 10 + a.z->i; }" 63
-- (an object that points to a type that is not complete where it is declared, a
-- function with such a parameter or result where it is defined, and a use of a
-- structure with a member that points to a type that is never complete are not
-- of the fragment)
#guard inRun "struct s *p; struct s { int v; }; struct s x = {4}; int main(void) { p = &x; return p->v; }" 4
#guard inRun "struct s; typedef struct s S; static S *p, *a[2]; struct s { int v; }; struct s x = {4}; int main(void) { a[1] = p = &x; return a[1]->v; }" 4
-- one that is used before the structure is complete, and one of a structure that never is
#guard outRun "struct s *p; int f(void) { return p != 0; } struct s { int v; }; int main(void) { return f() + 4; }" 4
#guard outRun "struct s *p; int main(void) { return p != 0; }" 0
#guard inRun "typedef struct s *sp; struct s { sp n; int v; }; int main(void) { struct s x = {0, 5}; sp p = &x; return p->v; }" 5
#guard outRun "struct s *id(struct s *p) { return p; } struct s { int v; }; int main(void) { struct s x = {3}; return id(&x)->v; }" 3
#guard outRun "struct t { struct never *p; int v; }; int main(void) { struct t a = {0, 2}; return a.v + !a.p; }" 3
-- a tag that only a parameter names has the scope of the prototype
-- (§6.2.1p4): the types are different ones
#guard bothReject "void f(struct s *p); struct s { int v; }; void f(struct s *p) { } int main(void) { return 0; }"
-- a tag declared as one of a structure and of a union (§6.7.2.3p2)
#guard bothReject "struct t { struct m *p; }; union m { int v; }; int main(void) { return 0; }"
-- an object of an incomplete type (§6.7p7), and a member
#guard bothReject "struct t { struct m p; }; struct m { int v; }; int main(void) { return 0; }"

-- a comparison and a conditional operator of constants, one of a floating type,
-- in the initializer of an object with static storage duration (§6.6p6, p8), as
-- fixed-point macros use them; also with a typedef name in the cast
def q16 : String := "typedef int q16_t; \n#define Q16(x) ((q16_t)((x) * 65536.0 + ((x) < 0 ? -0.5 : 0.5)))\n"
#guard inRun (q16 ++ "static const q16_t a = Q16(0.0625), b = Q16(-1.5), c[2] = { Q16(0), Q16(2) }; int main(void) { static q16_t d = Q16(1e-5); return a == 4096 && b == -98304 && c[0] == 0 && c[1] == 131072 && d == 1; }") 1
#guard inRun "static int a = 1.5 < 2, b = 2.0f >= 2, c = 0.1f == 0.1, d = 1 ? 2.5 : 3, e = (int)(0 ? 1 : 2.9) != 2; static double x = 1 > 2 ? 1 : 2.5f; static float y = 3 < 4 ? 1 : 2.0; int main(void) { return a * 1000 + b * 100 + c * 10 + d + e + (x == 2.5) + (y == 1); }" 1104
#guard inRun "int main(void) { return (1.0 < 2.0) + (1.0 > 2 ? 10 : 20) + (int)(1 ? 0.5 : 2) + (2.0 != 2); }" 21
-- outside the range of the type (§6.3.1.4p1): no constant expression (§6.6p4)
#guard (lunitOf (q16 ++ "static q16_t a = Q16(40000); int main(void) { return 0; }")).isNone
#guard (lunitOf (q16 ++ "static q16_t a = Q16(0.0 / 0.0); int main(void) { return 0; }")).isNone

/-! ### Bit-fields of any lvalue without side effects (§6.5.2.3p3, p4), and
compound assignments of a floating type to lvalues with side effects
(§6.5.16.2p3) -/

/-- Declarations for bit-fields of members, of elements and through pointers. -/
def bfDs : String := "struct c { unsigned m : 2, o : 3; signed s : 4; unsigned w : 13; }; struct d { int id; struct c c; struct { unsigned lo : 4, hi : 4; } n[2]; struct d *p; }; struct d g[2]; struct c *t[2]; int k; int two(void) { return 2; } "
#guard inRun (bfDs ++ "int main(void) { struct d *q = g; q->c.m = 7; q->c.o = 5; q->c.s = -3; return q->c.m * 100 + g[0].c.o * 10 - (*q).c.s; }") 353
#guard inRun (bfDs ++ "int main(void) { int i = 1; g[i].n[i].hi = 9; g[i].n[i - 1].lo = 17; (g + 1)->n[0].hi += 4; (&g[1])->n[i].hi--; return g[1].n[1].hi * 100 + g[1].n[0].lo * 10 + g[1].n[0].hi; }") 814
#guard inRun (bfDs ++ "int main(void) { g[0].p = &g[1]; g[1].p = g; g[0].p->p->p->c.w = 8191; g->p->c.w += two(); t[1] = &g[0].p->c; return t[k + 1]->w++ * 10 + t[1]->w; }") 12
-- the value of the assignment (§6.5.16p3), and the bits beside it (§3.14p2)
#guard inRun (bfDs ++ "int main(void) { struct d *q = &g[1]; q->c.o = 7; q->c.w = 5461; int r = q->c.s = 9; return (r + 8) * 10 + (q->c.o == 7) + (q->c.w == 5461) + q->c.m; }") 12
-- the structure is determined after the right operand, once (§6.5.16p3)
#guard inRun (bfDs ++ "int mv(void) { k = 1; return 2; } int main(void) { g[k].c.o += mv(); return g[0].c.o * 10 + g[1].c.o + (g[0].c.o + g[1].c.o == 2); }") 3
-- one that an expression with side effects or a call designates, and values of
-- floating types (§6.3.1.4p1)
#guard inRun (bfDs ++ "int main(void) { int i = 0; g[i++].c.o = 3; return i * 10 + g[0].c.o; }") 13
#guard inRun (bfDs ++ "struct d *f(void) { return g; } int main(void) { f()->c.o = 3; return g[0].c.o; }") 3
#guard inRun (bfDs ++ "struct d *f(void) { k++; return g; } int main(void) { f()->c.o = 3.9; f()->c.o *= 2.5; f()->c.s -= 1.5f; return g[0].c.o * 10 + k - g[0].c.s; }") 74
-- promoted whatever the rank of the declared type (§6.3.1.1p2, §6.7.2.1p10), also
-- as the value of an assignment, but not where the width is over that of `int`
#guard inRun "struct d { unsigned long long a : 3, b : 32, c : 33; }; int main(void) { struct d v = {1, 1, 1}; int n = v.a - 5 < 0; n += (v.a = 1) - 5 < 0; n += (v.a += 1) - 5 < 0; n += v.a++ - 5 < 0; n += v.a-- - 5 < 0; n += --v.a - 5 < 0; n += (0, v.a) - 5 < 0; n += (n ? v.a : v.b) - 5 < 0; return n * 10 + (v.b - 5 < 0) + (v.c - 5 < 0) + (sizeof(+v.b) == 4) + (sizeof(+v.c) == 8); }" 72
-- calls on both sides: the address is kept in an object of the function
-- (`Elab.keptName`)
#guard inRun (bfDs ++ "struct d *f(void) { return g; } int main(void) { f()->c.o = f()->c.m + 3; return g[0].c.o; }") 3
-- in the initializer list of an automatic array of structures, of a structure with
-- such a member and of a compound literal (§6.7.9p17, p21), with calls in the list
#guard inRun "struct c { unsigned m : 2, o : 3; signed s : 4; int k; }; int f(int x) { return x; } int main(void) { struct c v[2] = { { 1, 5, -3, 7 }, { .s = f(2), .k = 9 } }; struct { struct c c[2]; char e; } w = { .c[1].o = f(6) }; return v[0].m * 100 + v[0].o * 10 + v[1].s + (v[1].m == 0) + w.c[1].o + (v[0].s == -3) + w.c[0].o; }" 160
#guard inRun "struct c { unsigned m : 2, o : 3; }; int main(void) { int i = 1; struct c (*p)[2][2] = &(struct c[2][2]){ { { 1, 2 }, { 3, i++ + 5 } }, { { 2, 4 }, { 1, 7 } } }; return (*p)[0][1].o * 100 + (*p)[1][0].m * 10 + (*p)[1][1].o + i; }" 629
-- not of the fragment: a `volatile` or `const` structure, and one in parentheses
#guard outRun (bfDs ++ "int main(void) { volatile struct c v = {0}; v.o = 3; return 0; }") 0
#guard outRun (bfDs ++ "int main(void) { (g[1].c.o) = 3; return g[1].c.o; }") 3
#guard bothReject (bfDs ++ "int main(void) { const struct d *q = g; q->c.o = 3; return 0; }")
#guard bothReject (bfDs ++ "int main(void) { return &g[1].c.o != 0; }")
-- undefined: unsequenced side effects on a bit-field (§6.5p2), a null pointer
#guard (lunitOf (bfDs ++ "int main(void) { g[1].c.o = g[1].c.o++; return 0; }")).isSome
#guard coreRun (bfDs ++ "int main(void) { return g[0].p->c.o; }") == none
#guard coreRun (bfDs ++ "int main(void) { g[0].p->c.o = 1; return 0; }") == none
#guard coreRun (bfDs ++ "int main(void) { int i = 2; g[i].c.o = 1; return 0; }") == none

-- the structure is determined once (§6.5.16p3), where the bit-field lies in
-- what its lvalue reads: the first byte stored changes the index, the pointer
#guard inRun "struct t { unsigned next : 12, w : 4; } v[300]; int main(void) { v[v[0].next].next = 257; return (v[0].next == 257) + 2 * (v[1].next == 0) + 4 * (v[257].next == 0); }" 7
#guard inRun "struct t { unsigned next : 12, w : 4; } v[300]; int main(void) { v[v[0].next].next += 258; v[1].next = 255; v[v[2].next + 1].next++; int r = v[v[2].next + 2].next--; return (v[0].next == 258) + 2 * (v[1].next == 256) + 4 * (r == 0) + 8 * (v[2].next == 4095); }" 15
#guard inRun "union u { union u *q; struct { unsigned a : 8, b : 24; } s; }; union u x; int main(void) { x.q = &x; x.q->s.b = 0x123456; return x.s.b == 0x123456; }" 1
-- an assignment through an address in the right operand of another, and in a
-- function that it calls
#guard inRun (bfDs ++ "int f(int i) { g[i].c.o = 6; return g[i].c.o++; } int main(void) { g[k].c.w = (g[k + 1].c.w = 4100) + 1; g[k].c.o += f(k + 1); return (g[0].c.w == 4101) + 2 * (g[1].c.w == 4100) + 4 * (g[0].c.o == 6) + 8 * (g[1].c.o == 7); }") 15
-- the object for the address is one of the function, so no unit has an object of the implementation
#guard lobjsOf "struct s { int f : 9; } v[2]; int i; int main(void) { v[i].f = 1; return 0; }" == some [("v", false), ("i", false)]
#guard lobjsOf "struct s { int f : 9; } v; int i; int main(void) { v.f = 1; return 0; }" == some [("v", false), ("i", false)]
#guard lobjsOf "struct s { int f; } v[2]; int i; int main(void) { v[i].f = 1; return 0; }" == some [("v", false), ("i", false)]

-- `restrict` on a type that is no pointer type (§6.7.3p2); on one that a typedef
-- name names
#guard bothReject "int main(void) { int restrict x = 1; return x; }"
#guard bothReject "int f(const char restrict c) { return c; } int main(void) { return f(0); }"
#guard bothReject "struct s { restrict struct s *p; }; int main(void) { return 0; }"
#guard bothReject "int main(void) { return (int)(restrict unsigned)1; }"
#guard coreRunF "typedef int *ip; int f(restrict ip p) { return *p; } int main(void) { int x = 4; ip restrict q = &x; return f(q); }" == some 4

-- `*p++ op= e` and `a[i++] op= e`: the lvalue is evaluated once
#guard inRun "double y[3] = {1, 2, 3}, x[3] = {10, 20, 30}; int main(void) { double *p = y; const double *q = x; int n = 3; while (n--) *p++ += 0.5 * *q++; return (int)(y[0] + y[1] * 10 + y[2] * 100) + (p == y + 3) + (q == x + 3); }" 1928
#guard inRun "float a[3] = {1, 2, 3}; int main(void) { int i = 0; a[i++] *= 2.0; a[i++] -= 1; a[i--] /= 2; return i * 1000 + (int)(a[0] * 100 + a[1] * 10 + a[2] * 2); }" 1213
#guard inRun "int n[2] = {7, 8}; struct s { int k; double d; } v[2] = {{1, 1.5}, {2, 2.5}}; int main(void) { int *p = n; struct s *q = v; *p++ *= 1.5; *p-- += 0.75; q++->d += 1; (*q).d += q->k; return n[0] * 100 + n[1] * 10 + (int)(v[0].d + v[1].d) + (p == n) + (q == v + 1); }" 1089
-- the value of the assignment (§6.5.16p3), and one in the right operand of
-- another, and in a function that the right operand calls
#guard inRun "double a[2] = {1, 2}, b[2] = {3, 4}; int main(void) { double *p = a, *q = b; double r = *p++ += *q++ += 0.5; return (int)(r * 10) + (int)(b[0] * 10) + (p - a) + (q - b); }" 82
#guard inRun "double a[2] = {1, 2}, b[2] = {3, 4}; double f(void) { double *q = b; *q++ *= 2; return b[0]; } int main(void) { double *p = a; *p++ += f(); *p-- -= f(); return (int)(a[0] * 100 + a[1]) + (p == a); }" 691
-- the implementation's objects of `main`, where it may need them (`Ast.valueDecls`)
def mainOwn (src : String) : Option (List String) :=
  ((lunitIn (fun _ => default) src).bind fun r => r.1.lookup "main").map fun f => (ownDecls f.body).1.map (·.1)
#guard mainOwn "struct s { int f : 9; } v[2]; int i; int main(void) { v[i].f = 1; return 0; }" == some [".scratch", ".place"]
#guard mainOwn "struct s { int f : 9; } v[2]; int i; int main(void) { return v[i].f; }" == some []
#guard mainOwn "struct s { int f; } v[2]; int i; int main(void) { v[i].f = 1; return 0; }" == some []
#guard mainOwn "struct s { volatile int f : 9; } v; int main(void) { v.f |= 1; return 0; }" == some [".scratch", ".unit"]
#guard mainOwn "int f(int x) { x += 1; return x; } int main(void) { return f(1); }" == some []
#guard lobjsOf "double a[2]; int main(void) { double *p = a; *p++ += 1; return 0; }" == some [("a", false)]
#guard lobjsOf "double a[2]; int main(void) { double *p = a; *p += 1; p++; return 0; }" == some [("a", false)]
#guard lobjsOf "int a[2]; int main(void) { int *p = a; *p++ += 1; return 0; }" == some [("a", false)]
#guard mainOwn "double a[2]; int main(void) { double *p = a; *p++ += 1; return 0; }" == some [".scratch", ".place"]
#guard mainOwn "long double a[2]; int main(void) { long double *p = a; *p++ += 1; return 0; }" == some [".scratch", ".wide", ".place"]
-- the surface semantics itself, on the value of an expression, with the objects
-- `objs` as in `surfTrace`
def surfRet (objs : List (String × List Nat)) (src : String) : Option Int :=
  (surfTrace objs src).map (·.1)
def zs (n : Nat) : List Nat := List.replicate n 0
/-- Two elements with a bit-field of two bytes, which hold 0 and 3. -/
def tv (e : String) : Option Int :=
  surfRet [("v", [0, 0, 0, 0, 3, 0, 0, 0])]
    ("struct t { unsigned n : 12, w : 4; }; static struct t v[2]; int main(void) { return " ++ e ++ "; }")
-- a bit-field in the bytes that its lvalue reads is no error (§6.5.16p3)
#guard tv "v[v[0].n].n = 257, v[0].n * 10 + v[1].n" == some 2573
#guard tv "v[v[0].n].n += 258, v[0].n * 10 + v[1].n" == some 2583
#guard tv "v[v[0].n].n--, v[0].n * 10 + v[1].n" == some 40953
#guard tv "++v[v[0].n].n, v[0].n * 10 + v[1].n" == some 13
#guard tv "(v[v[0].n].n = 4099) * 10 + v[1].n" == some 33
-- unsequenced: the right operand changes what the lvalue reads, or the
-- bit-field (§6.5p2)
#guard tv "v[v[0].n].n = v[0].n++" == none
#guard tv "v[v[0].n].n = (v[1].n = 0)" == some 0
#guard tv "v[v[0].n].n += v[0].n = 0" == none
/-- An index, and two objects of the type `ty`, of `n` bytes, which hold 0. -/
def dv (ty : String) (n : Nat) (e : String) : Option Int :=
  surfRet [("i", zs 4), ("a", zs (2 * n))]
    ("static int i; static " ++ ty ++ " a[2]; int main(void) { return " ++ e ++ "; }")
-- the lvalue changes what the right operand reads (§6.5p2); an object of
-- another place is none
#guard dv "double" 8 "a[i++] += i" == none
#guard coreRunF "double a[2]; int main(void) { double *p = a + 2; *p++ += 1; return 0; }" == none
#guard coreRunF "int main(void) { double *p = 0; *p-- += 1; return 0; }" == none
-- other side effects in the lvalue, and a `long double`
#guard inRun "double a[3]; int f(void) { return 1; } int main(void) { double *p = a; *++p += 1; a[f()] += 2; ++*p++; return (int)a[1] * 10 + (int)(p - a); }" 42
#guard inRun "long double a[2]; int main(void) { long double *p = a; *p++ += 1.5L; return (int)(a[0] * 2) + (int)(p - a); }" 4
-- a floating constant that is the operand of a cast, in an integer constant
-- expression (§6.6p6)
#guard inRun "enum { E = (int)2.9, F = (unsigned char)(2.5f) + 1 }; int a[(int)3.7]; struct s { int x : (int)3.5; }; int main(void) { switch (E) { case (int)2.1: return E * 10 + F + (int)sizeof a; } return 0; }" 35
#guard lunitOf "enum { E = (signed char)300.5 }; int main(void) { return 0; }" == none
-- a call in both operands: the address is kept in an object of the function, one
-- for each level of such assignments in right operands (`Elab.placeNm`)
#guard inRun "double a[3]; int f(void) { return 1; } int main(void) { a[f()] += f(); return (int)a[1]; }" 1
#guard inRun "double a[3]; float b[3]; int n; int f(void) { n++; return 1; } int main(void) { a[f()] += b[f()] += a[f() + 1] += f(); return n * 10 + (int)(a[1] + b[1] + a[2]); }" 43
#guard inRun "double a[4]; int f(void) { return 1; } int main(void) { a[f() - 1] += a[f()] += a[f() + 1] += a[f() + 2] += f(); return (int)(a[0] + a[1] + a[2] + a[3]); }" 4
-- the function that the right operand calls keeps addresses too, and calls itself
#guard inRun "double a[5]; int id(int n) { return n; } double f(int n) { if (n) a[id(n)] += f(n - 1) + 1; return a[id(n)]; } int main(void) { return (int)f(4); }" 4
-- not of the fragment: a fifth level (`Elab.keptMax`); the elaborator uses its
-- temporaries for it
#guard outRun "double a[5]; int f(void) { return 1; } int main(void) { a[f() + 3] += a[f() - 1] += a[f()] += a[f() + 1] += a[f() + 2] += f(); return (int)(a[0] + a[1] + a[2] + a[3] + a[4]); }" 5
-- a volatile object: the address of one that an lvalue with side effects, a call or
-- a volatile access designates is kept in the same objects (`Elab.volatilePlace`)
#guard inRun "volatile int a[3]; int f(void) { return 1; } int main(void) { int i = 0; a[i++] += 2; a[f()] -= f(); --a[(i = 2)]; return a[0] * 10 + a[f()]++ - a[2] + i; }" 22
#guard inRun "volatile int a[4], k; int f(void) { a[k]++; return 1; } int main(void) { a[k] += 5; a[f() + 1] += a[f()] += f(); k++; a[k]++; return a[0] * 10 + a[1] + a[2]; }" 83
#guard inRun "volatile unsigned r[2]; volatile unsigned *reg(int i) { return r + i; } unsigned bit(int n) { *reg(1) |= 1u << n; return 1u << n; } int main(void) { *reg(0) |= bit(2); *reg(0) ^= bit(1); return r[0] * 10 + r[1]; }" 66
-- and with a value of a floating type
#guard inRun "volatile int a[3]; int main(void) { int i = 0; a[i++] += 2.5; return a[0] + i; }" 3
-- not of the fragment: `_Bool` with a postfix operator
#guard outRun "volatile _Bool b[2]; int main(void) { int i = 0; b[i++]++; return b[0] + i; }" 2
-- unsequenced (§6.5p2)
#guard lunitOf "volatile int a[3]; int main(void) { int i = 0; a[i++] += i; return 0; }" != none
#guard keptOf "volatile int a[3]; int f(void) { return 1; } int main(void) { a[f()] += f(); a[0] += f(); return 0; }" == [0, 1]
#guard keptOf "volatile int a[3]; int f(void) { return 1; } int main(void) { a[1] += f(); a[f()] += 2; return 0; }" == [0, 0]
#guard keptOf "volatile int a[2][2], *p[2], n; int f(void) { return 1; } int main(void) { a[1][0] += f(); p[1][0] += f(); a[n][0] += f(); return 0; }" == [0, 1]
#guard keptOf "volatile int a[2][2], *p[2], n[2]; int f(void) { return 1; } int main(void) { int i = 1; a[1][i] += f(); p[1][0] += f(); *p[i] += f(); return 0; }" == [0, 0]
#guard keptOf "struct r { volatile unsigned i, d[4]; } *q; int f(void) { return 1; } int main(void) { q->d[q->i] += f(); return 0; }" == [0, 1]
#guard keptOf "struct r { volatile unsigned i, d[4]; } *q; int f(void) { return 1; } int main(void) { q->d[1] += f(); q->i += f(); return 0; }" == [0, 0]
#guard keptOf "volatile int v; int a[3]; int f(void) { return 1; } int main(void) { a[f()] += f(); v += f(); return v; }" == [0, 0]
-- by the types of the operands, as far as the declarations of identifiers and
-- members say, not by what else the unit has
#guard keptOf "struct { int n[2]; double d; unsigned b : 3; } s[2]; double g(void) { return 1; } int f(void) { return 1; } int main(void) { s[0].n[f()] += f(); s[f()].d = f(); s[f()].n[0] += (int)g(); return 0; }" == [0, 0, 0]
#guard keptOf "struct { int n[2]; double d; unsigned b : 3; } s[2]; double g(void) { return 1; } int f(void) { return 1; } int main(void) { s[0].n[f()] += g(); s[f()].b = f(); return 0; }" == [0, 0, 1]
#guard keptOf "struct { double d; } s[2]; int f(void) { return 1; } int main(void) { s[f()].d += f(); return 0; }" == [0, 1]
#guard keptOf "typedef volatile unsigned V; struct r { V c; unsigned i; }; struct r *q(void); int f(void) { return 1; } int main(void) { q()->i += f(); return 0; }" == [0, 0]
#guard keptOf "typedef volatile unsigned V; struct r { V c; unsigned i; }; struct r *q(void); int f(void) { return 1; } int main(void) { q()->c += f(); return 0; }" == [0, 1]
#guard keptOf "typedef struct { long double ld; } max_align_t; struct { int n[2]; } s; int f(void) { return 1; } int main(void) { s.n[f()] += f(); return 0; }" == [0, 0]
#guard keptOf "struct { volatile int n[2]; } s; int f(void) { return 1; } int main(void) { s.n[f()] += f(); return 0; }" == [0, 1]
-- a function declares an object only for the levels that it uses, and a unit
-- without such assignments is not rewritten (`Ast.keepUnit`)
#guard keptOf "double a[3]; int f(void) { return 1; } int main(void) { a[f()] += f(); return 0; }" == [0, 1]
#guard keptOf "double a[3]; int f(void) { return 1; } int main(void) { a[f()] += a[f()] += f(); return 0; }" == [0, 2]
#guard keptOf "int a[3]; double x; int f(void) { return 1; } int main(void) { a[f()] += f(); x += f(); a[f()] = a[f()] = f(); return 0; }" == [0, 0]
-- for the common real type of an integer and a floating operand (§6.5.16.2p3), and
-- for a type that a typedef name hides
#guard keptOf "int a[3]; double f(void) { return 1; } int main(void) { a[(int)f()] += f(); return 0; }" == [0, 1]
#guard inRun "int a[3]; typedef float F; typedef F G[3]; G b; F f(void) { return 1.5f; } int i(void) { return 1; } int main(void) { a[i()] += f(); b[i()] += i(); return a[i()] * 10 + (int)b[i()]; }" 11

/-! ## Units whose trees are too deep for the walks through them

The steps of `safecc.Front.Rewrite` leave such a unit alone, as they rest on what is not in it. -/

/-- `n` parentheses around the identifier `f`, in the body of a function, and the definition of `f()`. -/
def deepUnit (n : Nat) : Ast.TransUnit :=
  [.fn 1 [.prim "int"] (.mk [] (.func (.ident "f") [] false)) [] [.stmt 1 (.return (some (.const (.int 1 .int))))],
   .fn 2 [.prim "int"] (.mk [] (.func (.ident "g") [] false)) []
    [.stmt 2 (.expr (some (n.repeat Ast.Expr.paren (.ident "f"))))]]
-- 17 levels of the tree for each pair of parentheses
#guard Ast.fitsUnit (deepUnit 3) && Ast.fitsUnit (deepUnit 3) 76 && !Ast.fitsUnit (deepUnit 3) 75 && !Ast.fitsUnit (deepUnit 4) 92

/-! ## Functions defined with an empty list (§6.7.6.3p14, `lvoidPars`, `lcompV`) -/

-- a function without parameters, declared with an empty list or `(void)` and only called without arguments
#guard inRun "int f() { return 3; } int main() { return f() - 3; }" 0
#guard inRun "int f(); int g(void) { return f(); } int f() { return 4; } int f(void); int main() { return g() - 4; }" 0
#guard inRun "static char *s(); static char *s() { return \"a\"; } int main() { return s()[0] - 97; }" 0
#guard inRun "static int n; static void f() { n++; } static int fact() { return n < 3 ? (n++, fact() + 1) : 0; } int main() { f(); return fact() - 2; }" 0
#guard inRun "int f(); int main() { return f(); } int f(void) { return 7; }" 7
-- a call with arguments is undefined (§6.5.2.2p6) and gets no meaning; one that is not executed is no error
#guard lunitOf "int f() { return 1; } int main(void) { return f(1); }" == none
#guard coreRunF "int f() { return 1; } int main(void) { return f(1); }" == none
#guard outRun "int f() { return 1; } int main(void) { if (0) f(1); return f(); }" 1
-- its type can be seen where it is a value or an operand (§6.3.2.1p4, §6.5.1.1p2)
#guard inRun "int f() { return 1; } int main(void) { int (*p)() = f; return p(); }" 1
#guard inRun "int f() { return 1; } int main(void) { int (*p)(void); p = f; return p(); }" 1
#guard inRun "int f() { return 1; } int main(void) { return (&f)(); }" 1
#guard inRun "int f() { return 1; } int main(void) { return _Generic(f, int (*)(void): 2, default: 1); }" 2
-- the composite type with another declaration in scope has a prototype (§6.2.7p3, p4, `lcompV`)
#guard inRun "int f() { return 1; } int main(void) { return _Generic(f, int (*)(int): 2, default: 1); }" 2
#guard inRun "int f() { return 1; } int f(void); int main(void) { return _Generic(f, int (*)(int): 2, default: 1); }" 1
#guard inRun "int f(void); int f() { return _Generic(f, int (*)(int): 2, default: 1); } int main(void) { return f(); }" 1
#guard inRun "int f(); int g(void) { return _Generic(f, int (*)(int): 2, default: 1); } int f(void) { return 0; } int main(void) { return g(); }" 2
-- a call through a pointer with a parameter is undefined (§6.5.2.2p6)
#guard coreRunF "int f() { return 1; } int main(void) { int (*p)(int) = f; return p(1); }" == none
-- in the compatibility with another declaration (§6.7.6.3p15)
#guard inRun "int f(); int f(int a) { return a; } int main(void) { return f(3); }" 3
#guard (lunitOf "int f(int); int f() { return 1; } int main(void) { return 0; }").isNone
#guard coreRunF "int f(int); int f() { return 1; } int main(void) { return 0; }" == none
-- a declaration in a block, and a name that is also that of a parameter or a member
#guard outRun "int main(void) { int f(); return f(); } int f() { return 4; }" 4
#guard outRun "int f() { return 4; } int main(void) { extern int f(void); return f(); }" 4
#guard inRun "int f() { return 1; } int g(int f) { return f; } int main(void) { return g(f()); }" 1
#guard inRun "struct s { int f; }; int f() { return 1; } int main(void) { struct s x = {2}; return f() + x.f; }" 3
-- a unit with such functions is its own rewriting
#guard match Id.run (safecc.Front.parseFile Target.rv64 (fun _ => (none : Option String)) "main.c" "int f(); int g(); int f(void) { return g(); } int g() { return 1; } int main() { return f(); }\n") with
  | .ok tu => Ast.plainUnit tu
  | .error _ => false

/-! ## Declarators of any form (§6.7.6, `ldcl`, `Ast.parenUnit`) -/

-- in parentheses (§6.7.6p6)
#guard inRun "static int (max)(int a, int b) { return a > b ? a : b; } int main(void) { return (max)(3, 4); }" 4
#guard inRun "static int (((f)))(int (x), int (*(p))) { return x + *p; } int main(void) { int (a) = 2, (*(q)) = &a; return f(1, q); }" 3
-- a parameter of function type and one of an array of structures are pointers (§6.7.6.3p7, p8)
#guard inRun "static int inc(int x) { return x + 1; } static int call(int f(int), int x) { return f(x) + (*f)(x); } int main(void) { return call(inc, 2); }" 6
#guard inRun "struct p { int x, y; }; static int f(const struct p a[static 1], int n) { return a[n].y; } int main(void) { struct p a[2] = {{1, 2}, {3, 4}}; return f(a, 1); }" 4
-- pointers to arrays
#guard inRun "static int f(int (*p)[3], int n) { return p[n][1]; } int main(void) { int b[2][3] = {{1, 2, 3}, {4, 5, 6}}; return f(b, 1); }" 5
#guard inRun "static int f(int (*const p)[2][2]) { return (*p)[1][0]; } int main(void) { int b[2][2] = {{1, 2}, {3, 4}}; return f(&b); }" 3
-- pointers to functions that return pointers to functions, and take them (§6.7.6.3p5)
#guard inRun "static int inc(int x) { return x + 1; } static int (*pick(int w))(int) { return w ? inc : 0; } int main(void) { int (*(*p)(int))(int) = pick; return p(1)(4); }" 5
#guard inRun "static int inc(int x) { return x + 1; } static int (*pick(int w))(int) { return w ? inc : 0; } static int (*(*const t[2])(int))(int) = { pick, pick }; int main(void) { return t[1](1)(6); }" 7
#guard inRun "struct s { int (*(*g)(int))[2]; }; typedef int (*(*w)(int))[2]; int main(void) { struct s x = {0}; w p = x.g; return p == 0; }" 1
-- the constraints: no array of functions, no function that returns an array or a function (§6.7.6.2p1, §6.7.6.3p1), no
-- `restrict` on a pointer to a function (§6.7.3p2)
#guard bothReject "int main(void) { int (*p[2])[] = {0}; int f[2](int); return 0; }"
#guard bothReject "int main(void) { int (*(*p)(int))(int)[2] = 0; return 0; }"
#guard bothReject "int main(void) { int (*(*restrict p)(int))(int) = 0; return p == 0; }"

/-! ## Everyday C

One construct in each program, which exits with 0. They were chosen to look for gaps, so they are no measure of
what is covered. The first list is of the fragment. -/

def everyday : List String := [
  "#include <stddef.h>\nint main(void) { const wchar_t *s = L\"ab\"; return s[1] != 98; }",
  -- `long double` and large structures for `...`
  "#include <stdarg.h>\nstatic int f(int n, ...) { va_list a; va_start(a, n); int x = va_arg(a, int); va_end(a); return x; } struct p { int x[9]; }; int main(void) { struct p q = {{1, 2}}; return f(1, 0, q); }",
  "#include <stdarg.h>\nstatic int f(int n, ...) { va_list a; va_start(a, n); long double x = va_arg(a, long double); va_end(a); return (int)x; } int main(void) { return f(1, 2.0L) - 2; }",
  "enum { N = 3 }; int main(void) { return sizeof(int[N]) != 12; }",
  "struct s { int a; }; static struct s *p = &(struct s){ 9 }; int main(void) { return p->a - 9; }",
  "struct s { int a; }; int main(void) { struct s x, y = {3}; return (x = y).a - 3; }",
  "int main(void) { double m = 2; return (int)(const double)m - 2; }",
  "struct s { int a; }; int main(void) { struct s x = {1}; void *p = &x; return ((struct s *)p)->a - 1; }",
  "struct p { int x, y; }; static int f(struct p p) { return p.y; } int main(void) { return f((struct p){1, 2}) - 2; }",
  "int v = 3; static int f(void) { extern int v; return v; } int main(void) { return f() - 3; }",
  "int main(void) { extern int g(int); return g(1) - 2; } int g(int x) { return x + 1; }",
  "struct s { int d[2]; }; static struct s mk(void) { struct s s = {{1, 2}}; return s; } int main(void) { return mk().d[1] - 2; }",
  "static int a(int x) { return x; } static int b(int x) { return -x; } static int (*const t[2])(int) = { a, b }; int main(void) { return t[1](0); }",
  "typedef int (*fn)(int); static int a(int x) { return x; } static fn c(int i) { return a; } static fn (*const t[1])(int) = { c }; int main(void) { return t[0](1)(0); }",
  "static const int t[3]; static int f(void) { return t[1]; } static const int t[3] = {1, 2}; int main(void) { return f() - 2; }",
  "#define T(x) _Generic((x), int: 1, double: 2, char *: 3, default: 0)\nint main(void) { return T(1) + T(1.0) + T(\"a\") - 6; }",
  "int main(void) { int i = 0; for (;;) { if (++i > 3) goto out; } out: return i - 4; }",
  "int f2(int c, int b) { return c - b; }\nint (*f1(int a, int b))(int c, int b) { if (a != b) return f2; return 0; }\nint main(void) { int (* (*p)(int a, int b))(int c, int d) = f1; return (*(*p)(0, 2))(2, 2); }",
  "int main() { return 0; }",
  "typedef enum { A, B } e; static int f(e x) { return x == B; } int main(void) { return f(B) - 1; }",
  "int f(); int main(void) { return f() - 3; } int f(void) { return 3; }",
  "static int f() { return 3; } int main(void) { return f() - 3; }",
  "static int f(int x) { return x; } int (*g)() = 0; int main(void) { g = f; return g(0); }",
  "int f(); int main(void) { return f(0); } int f(int x) { return x; }",
  "#include <stddef.h>\nstruct s { int a, i; }; static const size_t o[] = { offsetof(struct s, a), offsetof(struct s, i) }; int main(void) { return (int)o[1] - 4; }",
  "static int f(int a, int b, int c, int d, int e, int g, int h, int i, int j) { return a + j; } int main(void) { return f(1, 2, 3, 4, 5, 6, 7, 8, 9) - 10; }",
  "static int f(int p[][3], int n) { return p[n][1]; } int main(void) { int b[2][3] = {{1, 2, 3}}; return f(b, 0) - 2; }",
  "static int f(int (*p)[3]) { return (*p)[1]; } int main(void) { int b[3] = {1, 2, 3}; return f(&b) - 2; }",
  "typedef int row[3]; static int f(row *p) { return (*p)[1]; } int main(void) { int b[3] = {1, 2, 3}; return f(&b) - 2; }",
  "static int f(int a[const 2]) { return a[1]; } int main(void) { int b[2] = {1, 2}; return f(b) - 2; }",
  "static int inc(int x) { return x + 1; } static int call(int f(int), int x) { return f(x); } int main(void) { return call(inc, 2) - 3; }",
  "static int inc(int x) { return x + 1; } static int call(int (*f)(int), int x) { return f(x); } int main(void) { return call(inc, 2) - 3; }",
  "static void cp(char *restrict d, const char *restrict s) { while ((*d++ = *s++)) ; } int main(void) { char b[3]; cp(b, \"a\"); return b[1]; }",
  "static int (max)(int a, int b) { return a > b ? a : b; } int main(void) { return (max)(1, 2) - 2; }",
  "int main(void) { int g(int); return g(1) - 2; } int g(int x) { return x + 1; }",
  "static const char *const n[] = {\"a\", \"b\"}; int main(void) { const char *const *p = n; return p[1][0] - 98; }",
  "static int inc(int x) { return x + 1; } static int (*pick(int w))(int) { return w ? inc : 0; } int main(void) { return pick(1)(2) - 3; }",
  "typedef int (*fn)(int); static int inc(int x) { return x + 1; } static fn pick(int w) { return w ? inc : 0; } int main(void) { return pick(1)(2) - 3; }",
  "_Static_assert(sizeof(int) == 4, \"int\" \" is 4\"); int main(void) { return 0; }",
  "#include <stddef.h>\nstruct s { int a, i; }; _Static_assert(offsetof(struct s, i) == 4, \"o\"); int main(void) { return 0; }",
  "struct s { int a; }; int main(void) { static struct s t[2] = {{1}, {2}}; return t[1].a - 2; }",
  "int main(void) { const char *s = u8\"ab\"; return s[1] != 98; }",
  "union u { int i; float f; }; static union u mk(void) { union u u; u.i = 0; return u; } int main(void) { union u x = mk(); return x.i; }",
  "#include <stdarg.h>\nstruct p { int x, y; }; static int f(int n, ...) { va_list a; va_start(a, n); struct p q = va_arg(a, struct p); va_end(a); return q.y; } int main(void) { struct p q = {1, 2}; return f(1, q) - 2; }",
  "int foo(void); int foo(void);\nint main(void) { return 0; }",
  "struct list; static struct list *head; struct list { int v; struct list *next; }; int main(void) { return head != 0; }",
  "int main(void) { int a; int *p = &a; _Bool b = p; if (!b) return 1; b = p; return b != 1; }",
  "static _Bool has(const int *p) { return p; } int main(void) { int a = 0; return !has(&a); }",
  "extern int t[]; static int f(void) { return t[1]; } int t[2] = {1, 2}; int main(void) { return f() - 2; }",
  "extern const char *names[]; static char f(int i) { return names[i][0]; } const char *names[] = {\"ab\", \"c\"}; int main(void) { return f(1) - 'c' + (int)(sizeof names / sizeof names[0]) - 2; }",
  "int one[]; int main(void) { return one[0]; }",
  "static int f(int x) { return x; } int main(void) { return _Generic(&f, int (*)(int): 0, default: 1); }",
  "static void g(void) { ((void (*)(void))0)(); } int main(void) { return 0; }",
  "int main(void) { char a = 0; return _Generic(a, char: 0, int[4]: 2, default: 5); }",
  "static void h(void) { } void (*const table[2])(void) = { h, (void (*)(void))0 }; int main(void) { table[0](); return table[1] != (void (*)(void))0; }",
  "static int f(int a, const char *b) { return a + !b; } int main(void) { void (*p)(void) = (void (*)(void))f; return ((int (*)(int a, const char *b))p)(0, \"\"); }",
  "int main(void) { int a[2][3] = {{0}}; int *p = a[0]; return (*(int (*)[3])p)[1] + (int)sizeof(int[3]) - 12; }",
  "int f(a, b) int a; char b; { return a + b; } int main(void) { return f(1, 2) - 3; }",
  "int f(int a, int b, int c, int d, int e, int g, int h, int i, char j) { return a + j; } int main(void) { return f(1, 0, 0, 0, 0, 0, 0, 0, 258) - 3; }"]
#guard everyday.all fun src => inRun src 0
-- an integer that is the address of a function whose address was converted to an integer designates that function again
-- (§6.3.2.3p5, implementation-defined); another integer designates none, and the type of the call has to be that of the function (§6.5.2.2p9)
#guard inRun "static int f(void) { return 7; } int main(void) { unsigned long p = (unsigned long)f; return ((int (*)(void))p)(); }" 7
#guard inRun "static int f(void) { return 7; } static int g(void) { return 1; } int main(void) { unsigned long p[2] = {(unsigned long)f, (unsigned long)g}; p[0] ^= p[1]; p[1] ^= p[0]; return ((int (*)(void))p[1])() + (p[1] == (unsigned long)&f); }" 8
#guard coreRun "static int f(void) { return 7; } int main(void) { unsigned long p = (unsigned long)f + 1; return ((int (*)(void))p)(); }" == none
#guard coreRun "static int f(void) { return 7; } int main(void) { unsigned long p = (unsigned long)f; return ((int (*)(int))p)(1); }" == none
#guard coreRun "static int f(void) { return 7; } int main(void) { unsigned long p = (unsigned long)f; return *(int *)p; }" == none
#guard coreRun "static int f(void) { return 7; } int main(void) { return ((int (*)(void))4096ul)(); }" == none
-- a tentative definition with internal linkage and an incomplete type is undefined (§6.9.2p3): the compiler takes it, the semantics does not
#guard outRun "static int t[]; static int f(void) { return t[1]; } static int t[] = {1, 2}; int main(void) { return f() - 2; }" 0
-- an array whose size or address is taken before it is complete, or whose size a name gives, keeps its declaration (`Ast.dimUnit`)
#guard outRun "extern int t[]; static int f(void) { return (*&t)[1]; } int t[2] = {1, 2}; int main(void) { return f() - 2; }" 0
#guard outRun "extern int t[]; static int f(void) { return t[1]; } enum { N = 2 }; int t[N] = {1, 2}; int main(void) { return f() - 2; }" 0
-- a pointer is converted to no other integer type without a cast (§6.5.16.1p1), and to a bit-field of type `_Bool` not in the fragment
#guard lunitOf "int main(void) { int a; int b = &a; return b; }" == none
#guard lunitOf "static int f(int *p) { return p; } int main(void) { return f(0); }" == none
#guard lunitOf "static int f(char c) { return c; } int main(void) { int a; return f(&a); }" == none
#guard lunitOf "struct s { _Bool b : 1; }; int main(void) { struct s s; s.b = &s; return s.b; }" == none
#guard lunitOf "static int a; static _Bool b = &a; int main(void) { return b; }" == none

/-- The programs outside the fragment, by what is missing: a list that shrinks. -/
def everydayOut : List (String × List String) := [
  ("declarators of parameters, and declarators in parentheses", [
    "static int inc(int x) { return x + 1; } static int app(int (*g)(int), int x) { return g(x); } static int call(int (*f)(int (*)(int), int), int x) { return f(inc, x); } int main(void) { return call(app, 2) - 3; }"]),
  ("type names with array and function declarators that name something of the function", [
    "int main(void) { struct s { int a; } x[2] = {{0}}; struct s *p = x; return (*(struct s (*)[2])p)[1].a; }",
    "int main(void) { enum { N = 3 }; return sizeof(int[N]) != 12; }"]),
  ("`_Alignas` in a `for` statement, with an array of unknown size or the definition of a structure, `register` structures", [
    "int main(void) { _Alignas(16) char b[] = { 0, 1 }; return b[0]; }",
    "int main(void) { _Alignas(16) struct { int a; } b = { 0 }; return b.a; }",
    "int main(void) { for (_Alignas(16) char i = 0; i < 2; i++) ; return 0; }",
    "struct s { int a; }; int main(void) { register struct s v = { 4 }; return v.a - 4; }"]),
  ("tags defined in expressions", [
    "struct s { int a; } *p = &(struct s){ 9 }; int main(void) { return p->a - 9; }",
    "int main(void) { return (int)sizeof(struct s { int a; }) - 4; }"]),
  ("a volatile `long double` with an initializer in a block, and a volatile bit-field", [
    "struct s { volatile unsigned a : 3; }; int main(void) { struct s s = {0}; s.a += 1.5; return s.a - 1; }",
    "int main(void) { volatile long double g = 1.5L; return g != 1.5L; }"]),
  ("functions that get a prototype later and are more than called before", [
    "int f(); int g(void) { int (*p)() = f; return p(0); } int f(int x) { return x; } int main(void) { return g(); }",
    "int f(); int g(int f) { return f; } int f(int x) { return x; } int main(void) { return f(g(0)); }"])]
#guard everydayOut.all fun (_, srcs) => srcs.all fun src => outRun src 0

end SemTests
