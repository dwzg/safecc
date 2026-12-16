-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.PStmt

/-!
# `switch`, `case`, `default` and labeled statements

The statements of `safecc.Front.Sem.PStmt` with `switch` statements
(§6.8.4.2), the `case` and `default` labels of their bodies and ordinary
labels (§6.8.1), over the expressions of `safecc.Front.Sem.PEff`.

A `switch` jumps into its body (§6.8.4.2p4): to the statement after the
`case` label whose constant, converted to the promoted type of the
controlling expression, is its value, or else to the statement after the
`default` label, or else past the body (§6.8.4.2p5). The `case` and
`default` labels of a `switch` are those of its body that are not in
the body of a `switch` inside it (§6.8.4.2p3). So the semantics
(`LExec`) relates a memory, a statement and where its execution starts
(`none` at its beginning, `some t` at the label `t` inside it) to how
the execution ends. A jump into a loop body starts the body there, and
the loop goes on as usual after it (§6.8.5p4); a jump into a `for`
skips its first clause. `break` ends the `switch` (§6.8.6.3p2).

The constant expression of a `case` label is here an integer constant
or a character constant (§6.6p6, §6.4.4.1, §6.4.4.4).
-/

namespace safecc.Front.Sem

open safecc.C

/-- A label a `switch` jumps to: the `case` label of the value `v`, for
a controlling expression of the promoted type `k`, or `default`. -/
inductive Tgt where
  | case (k : IntKind) (v : Int)
  | dflt
  deriving DecidableEq

variable (dm : DataModel) (σ : PEnv)

/-- The value of the constant expression of a `case` label of the
fragment: an integer or character constant of its type (§6.4.4.1p5,
§6.4.4.4p10). -/
def caseVal : Ast.Expr → Option Int
  | .const (.int v k) | .const (.char v k) => if dm.inRange k v then some v else none
  | _ => none

/-- Whether `case e:` is the label `t`: its constant, converted to the
promoted type of the controlling expression, is the value (§6.8.4.2p5). -/
def hitCase (e : Ast.Expr) : Tgt → Bool
  | .case k v => (caseVal dm e).any fun w => dm.convert k w == v
  | .dflt => false

mutual
/-- Whether the label `t` is in `s`, outside the body of a `switch` in
`s` (§6.8.4.2p3). -/
def hasL (t : Tgt) : Ast.Stmt → Bool
  | .labeled _ b => hasL t b
  | .case e b => hitCase dm e t || hasL t b
  | .default b => t == .dflt || hasL t b
  | .compound items => hasLI t items
  | .ifThen _ b | .while _ b | .doWhile b _ | .for _ _ _ b => hasL t b
  | .ifElse _ a b => hasL t a || hasL t b
  | _ => false

/-- Whether the label `t` is in the block items. -/
def hasLI (t : Tgt) : List Ast.BlockItem → Bool
  | [] => false
  | .stmt _ s :: rest => hasL t s || hasLI t rest
  | .decl .. :: rest => hasLI t rest
end

/-- The promoted type of the controlling expression of a `switch`, which
has integer type (§6.8.4.2p1, p5, §6.3.1.1p2). -/
def swKind (c : Ast.Expr) : Option IntKind :=
  match qty dm σ c with
  | some cl => match cl.vt with
    | .int k => some (dm.promote k)
    | _ => none
  | none => none

/-- `break` ends the `switch` (§6.8.6.3p2). -/
def brkN : SRes → SRes
  | .ok .brk m => .ok .normal m
  | r => r

mutual
/-- Whether a statement is of the fragment. -/
def lstmtOk : Ast.Stmt → Bool
  | .expr none | .break | .continue => true
  | .expr (some e) => peffOk dm σ e
  | .ifThen c t => pcondOk dm σ c && lstmtOk t
  | .ifElse c t e => pcondOk dm σ c && lstmtOk t && lstmtOk e
  | .while c b | .doWhile b c => pcondOk dm σ c && lstmtOk b
  | .for i c st b =>
    i.all (peffOk dm σ) && c.all (pcondOk dm σ) && st.all (peffOk dm σ) && lstmtOk b
  | .compound items => litemsOk items
  | .labeled _ b | .default b => lstmtOk b
  | .case e b => (caseVal dm e).isSome && lstmtOk b
  | .switch c b => (swKind dm σ c).isSome && lstmtOk b
  | _ => false

/-- Whether block items are of the fragment: statements. -/
def litemsOk : List Ast.BlockItem → Bool
  | [] => true
  | .stmt _ s :: rest => lstmtOk s && litemsOk rest
  | .decl .. :: _ => false
end

local notation "ef" => peff dm σ
local notation "cv" => pcval dm σ

mutual
/-- The execution of a statement from its beginning (`none`) or from the
label `t` in it (`some t`), in memory `m`, ends with `r`. From the
beginning, the rules are those of `Exec`, and:
- a labeled statement executes the statement after its label (§6.8.1p4);
- `switch` evaluates its controlling expression, converts it to its
  promoted type, and executes its body from the `case` label of that
  value, or else from `default`, or else not at all (§6.8.4.2p4, p5);
  a `break` in the body ends the `switch` (`brkN`, §6.8.6.3p2).
From a label: the statement whose label it is runs from its beginning;
a compound statement runs from the block item with the label, then the
items after it (§6.8p3); `if` runs the substatement with the label; a
loop runs its body from the label, then goes on as after its body
(§6.8.5p4). -/
inductive LExec : Mem → Ast.Stmt → Option Tgt → SRes → Prop
  | null {m} : LExec m (.expr none) none (.ok .normal m)
  | expr {m e m'} : ef m e = .ok m' → LExec m (.expr (some e)) none (.ok .normal m')
  | exprErr {m e x} : ef m e = .error x → LExec m (.expr (some e)) none (ofErr x)
  | ifThenT {m c t x m1 r} : cv m c = .ok (x, m1) → x ≠ 0 → LExec m1 t none r →
      LExec m (.ifThen c t) none r
  | ifThenF {m c t m1} : cv m c = .ok (0, m1) → LExec m (.ifThen c t) none (.ok .normal m1)
  | ifThenErr {m c t x} : cv m c = .error x → LExec m (.ifThen c t) none (ofErr x)
  | ifElseT {m c t e x m1 r} : cv m c = .ok (x, m1) → x ≠ 0 → LExec m1 t none r →
      LExec m (.ifElse c t e) none r
  | ifElseF {m c t e m1 r} : cv m c = .ok (0, m1) → LExec m1 e none r →
      LExec m (.ifElse c t e) none r
  | ifElseErr {m c t e x} : cv m c = .error x → LExec m (.ifElse c t e) none (ofErr x)
  | whileF {m c b m1} : cv m c = .ok (0, m1) → LExec m (.while c b) none (.ok .normal m1)
  | whileErr {m c b x} : cv m c = .error x → LExec m (.while c b) none (ofErr x)
  | whileBrk {m c b x m1 m'} : cv m c = .ok (x, m1) → x ≠ 0 →
      LExec m1 b none (.ok .brk m') → LExec m (.while c b) none (.ok .normal m')
  | whileBodyErr {m c b x m1 r} : cv m c = .ok (x, m1) → x ≠ 0 → LExec m1 b none r →
      r.failed = true → LExec m (.while c b) none r
  | whileNext {m c b x m1 o m' r} : cv m c = .ok (x, m1) → x ≠ 0 →
      LExec m1 b none (.ok o m') → o ≠ .brk → LExec m' (.while c b) none r →
      LExec m (.while c b) none r
  | doBrk {m b c m'} : LExec m b none (.ok .brk m') → LExec m (.doWhile b c) none (.ok .normal m')
  | doBodyErr {m b c r} : LExec m b none r → r.failed = true → LExec m (.doWhile b c) none r
  | doF {m b c o m' m1} : LExec m b none (.ok o m') → o ≠ .brk → cv m' c = .ok (0, m1) →
      LExec m (.doWhile b c) none (.ok .normal m1)
  | doCondErr {m b c o m' x} : LExec m b none (.ok o m') → o ≠ .brk → cv m' c = .error x →
      LExec m (.doWhile b c) none (ofErr x)
  | doNext {m b c o m' x m1 r} : LExec m b none (.ok o m') → o ≠ .brk → cv m' c = .ok (x, m1) →
      x ≠ 0 → LExec m1 (.doWhile b c) none r → LExec m (.doWhile b c) none r
  | forInit {m i c st b m1 r} : ef m i = .ok m1 → LExec m1 (.for none c st b) none r →
      LExec m (.for (some i) c st b) none r
  | forInitErr {m i c st b x} : ef m i = .error x →
      LExec m (.for (some i) c st b) none (ofErr x)
  | forF {m c st b m1} : condv cv m c = .ok (0, m1) →
      LExec m (.for none c st b) none (.ok .normal m1)
  | forCondErr {m c st b x} : condv cv m c = .error x →
      LExec m (.for none c st b) none (ofErr x)
  | forBrk {m c st b x m1 m'} : condv cv m c = .ok (x, m1) → x ≠ 0 →
      LExec m1 b none (.ok .brk m') → LExec m (.for none c st b) none (.ok .normal m')
  | forBodyErr {m c st b x m1 r} : condv cv m c = .ok (x, m1) → x ≠ 0 → LExec m1 b none r →
      r.failed = true → LExec m (.for none c st b) none r
  | forStepErr {m c st b x m1 o m' y} : condv cv m c = .ok (x, m1) → x ≠ 0 →
      LExec m1 b none (.ok o m') → o ≠ .brk → stepv ef m' st = .error y →
      LExec m (.for none c st b) none (ofErr y)
  | forNext {m c st b x m1 o m' m'' r} : condv cv m c = .ok (x, m1) → x ≠ 0 →
      LExec m1 b none (.ok o m') → o ≠ .brk → stepv ef m' st = .ok m'' →
      LExec m'' (.for none c st b) none r → LExec m (.for none c st b) none r
  | brk {m} : LExec m .break none (.ok .brk m)
  | cont {m} : LExec m .continue none (.ok .cont m)
  | block {m items r} : LItems m items none r → LExec m (.compound items) none r
  | labeled {m l b r} : LExec m b none r → LExec m (.labeled l b) none r
  | case {m e b r} : LExec m b none r → LExec m (.case e b) none r
  | default {m b r} : LExec m b none r → LExec m (.default b) none r
  | switchErr {m c b x} : cv m c = .error x → LExec m (.switch c b) none (ofErr x)
  | switchNone {m c b k x m1} : swKind dm σ c = some k → cv m c = .ok (x, m1) →
      hasL dm (.case k (dm.convert k x)) b = false → hasL dm .dflt b = false →
      LExec m (.switch c b) none (.ok .normal m1)
  | switchCase {m c b k x m1 r} : swKind dm σ c = some k → cv m c = .ok (x, m1) →
      hasL dm (.case k (dm.convert k x)) b = true →
      LExec m1 b (some (.case k (dm.convert k x))) r → LExec m (.switch c b) none (brkN r)
  | switchDflt {m c b k x m1 r} : swKind dm σ c = some k → cv m c = .ok (x, m1) →
      hasL dm (.case k (dm.convert k x)) b = false → hasL dm .dflt b = true →
      LExec m1 b (some .dflt) r → LExec m (.switch c b) none (brkN r)
  -- from a label
  | labeledL {m l b t r} : LExec m b (some t) r → LExec m (.labeled l b) (some t) r
  | caseHit {m e b t r} : hitCase dm e t = true → LExec m b none r →
      LExec m (.case e b) (some t) r
  | caseL {m e b t r} : hitCase dm e t = false → LExec m b (some t) r →
      LExec m (.case e b) (some t) r
  | defaultHit {m b r} : LExec m b none r → LExec m (.default b) (some .dflt) r
  | defaultL {m b t r} : t ≠ .dflt → LExec m b (some t) r → LExec m (.default b) (some t) r
  | blockL {m items t r} : LItems m items (some t) r → LExec m (.compound items) (some t) r
  | ifThenL {m c b t r} : hasL dm t b = true → LExec m b (some t) r →
      LExec m (.ifThen c b) (some t) r
  | ifElseL1 {m c a b t r} : hasL dm t a = true → LExec m a (some t) r →
      LExec m (.ifElse c a b) (some t) r
  | ifElseL2 {m c a b t r} : hasL dm t a = false → LExec m b (some t) r →
      LExec m (.ifElse c a b) (some t) r
  | whileLBrk {m c b t m'} : LExec m b (some t) (.ok .brk m') →
      LExec m (.while c b) (some t) (.ok .normal m')
  | whileLErr {m c b t r} : LExec m b (some t) r → r.failed = true →
      LExec m (.while c b) (some t) r
  | whileLNext {m c b t o m' r} : LExec m b (some t) (.ok o m') → o ≠ .brk →
      LExec m' (.while c b) none r → LExec m (.while c b) (some t) r
  | doLBrk {m b c t m'} : LExec m b (some t) (.ok .brk m') →
      LExec m (.doWhile b c) (some t) (.ok .normal m')
  | doLErr {m b c t r} : LExec m b (some t) r → r.failed = true →
      LExec m (.doWhile b c) (some t) r
  | doLF {m b c t o m' m1} : LExec m b (some t) (.ok o m') → o ≠ .brk → cv m' c = .ok (0, m1) →
      LExec m (.doWhile b c) (some t) (.ok .normal m1)
  | doLCondErr {m b c t o m' x} : LExec m b (some t) (.ok o m') → o ≠ .brk →
      cv m' c = .error x → LExec m (.doWhile b c) (some t) (ofErr x)
  | doLNext {m b c t o m' x m1 r} : LExec m b (some t) (.ok o m') → o ≠ .brk →
      cv m' c = .ok (x, m1) → x ≠ 0 → LExec m1 (.doWhile b c) none r →
      LExec m (.doWhile b c) (some t) r
  | forInitL {m i c st b t r} : LExec m (.for none c st b) (some t) r →
      LExec m (.for (some i) c st b) (some t) r
  | forLBrk {m c st b t m'} : LExec m b (some t) (.ok .brk m') →
      LExec m (.for none c st b) (some t) (.ok .normal m')
  | forLErr {m c st b t r} : LExec m b (some t) r → r.failed = true →
      LExec m (.for none c st b) (some t) r
  | forLStepErr {m c st b t o m' y} : LExec m b (some t) (.ok o m') → o ≠ .brk →
      stepv ef m' st = .error y → LExec m (.for none c st b) (some t) (ofErr y)
  | forLNext {m c st b t o m' m'' r} : LExec m b (some t) (.ok o m') → o ≠ .brk →
      stepv ef m' st = .ok m'' → LExec m'' (.for none c st b) none r →
      LExec m (.for none c st b) (some t) r

/-- The execution of block items from their beginning or from a label
in them (§6.8p3). -/
inductive LItems : Mem → List Ast.BlockItem → Option Tgt → SRes → Prop
  | nil {m} : LItems m [] none (.ok .normal m)
  | next {m l s rest m' r} : LExec m s none (.ok .normal m') → LItems m' rest none r →
      LItems m (.stmt l s :: rest) none r
  | stop {m l s rest r} : LExec m s none r → (∀ m', r ≠ .ok .normal m') →
      LItems m (.stmt l s :: rest) none r
  | nextL {m l s rest t m' r} : hasL dm t s = true → LExec m s (some t) (.ok .normal m') →
      LItems m' rest none r → LItems m (.stmt l s :: rest) (some t) r
  | stopL {m l s rest t r} : hasL dm t s = true → LExec m s (some t) r →
      (∀ m', r ≠ .ok .normal m') → LItems m (.stmt l s :: rest) (some t) r
  | skipL {m l s rest t r} : hasL dm t s = false → LItems m rest (some t) r →
      LItems m (.stmt l s :: rest) (some t) r
end

end safecc.Front.Sem
