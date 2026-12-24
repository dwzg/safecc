-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Cfg

/-!
# Pass 2: from structured statements to a control-flow graph

Translates flat-language function bodies (`safecc.Compiler.Flat`) into
graphs (`safecc.Compiler.Cfg`).

The translation of a statement is given the node to continue at when the
statement completes normally, and a context: the number of enclosing blocks
(scopes), and the targets of `break`, `continue` and of each `goto` label,
each with the scope depth it lies at. A jump to a target closes the scopes
in between, one per node (`chain`); so does `return`, whose `ret` node
then has no scope left to close.

## Labels

Executing a statement *seeking* a label `l` (the C semantics' way of
performing a jump, `safecc.C.Interp`) enters the statements on the way to
`l`: it allocates the objects of each block it enters, skips everything
else, and resumes normal execution at `l`. The translation of a statement
therefore also returns its *seek points*: for each label inside, the node
that does just that (`enter` for each block on the way, then the labeled
statement's code).

* A `goto l` raised inside a statement that catches `l`
  (`Stmt.catches`: a sequence, `if` or labeled statement containing `l`)
  jumps to that statement's seek point for `l`. The translation of a
  catching statement reserves a node for each label it catches, gives
  those nodes to the statements inside as `goto` targets, and fills them in
  once its seek points are known.
* A `switch` jumps through a table built from its body's seek points for
  `case` labels (in the order the C semantics searches them), else to the
  seek point for `default`, else past the body.
-/

namespace safecc.Compiler.CfgGen

open safecc.C (Ident Label Fun Prog)
open Flat (Temp Code)
open Cfg (Node Instr Graph)

/-- The translation monad: the code built so far. -/
abbrev M := StateM (Array Instr)

/-- Add an instruction; its node. -/
def emit (i : Instr) : M Node := modifyGet fun a => (a.size, a.push i)

/-- Reserve a node, to be filled in by `patch`. -/
def reserve : M Node := emit .unreachable

/-- Fill in a reserved node. -/
def patch (n : Node) (i : Instr) : M Unit := modify fun a => a.setIfInBounds n i

/-- A jump target: a node and the number of scopes open there. -/
abbrev Target := Node × Nat

/-- The context of a statement's translation. -/
structure TCtx where
  /-- Open scopes. -/
  depth : Nat := 0
  brk : Option Target := none
  cont : Option Target := none
  /-- Targets of `goto`, innermost catcher first. -/
  gotos : List (Ident × Target) := []
  /-- An `unreachable` node: the target of a `break`, `continue` or `goto`
  that has none. -/
  stop : Node

namespace TCtx

/-- The context inside a statement that catches the labels of `ts`, whose
targets are the nodes given. -/
def push (tc : TCtx) (ts : List (Ident × Node)) : TCtx :=
  { tc with gotos := ts.map (fun (l, n) => (l, (n, tc.depth))) ++ tc.gotos }

/-- The context inside a loop body. -/
def loop (tc : TCtx) (brk cont : Node) : TCtx :=
  { tc with brk := some (brk, tc.depth), cont := some (cont, tc.depth) }

/-- The context inside a `switch` body. -/
def withBrk (tc : TCtx) (brk : Node) : TCtx := { tc with brk := some (brk, tc.depth) }

/-- The context inside a block. -/
def deeper (tc : TCtx) : TCtx := { tc with depth := tc.depth + 1 }

/-- A jump target, or `stop`. -/
def target (tc : TCtx) (t : Option Target) : Target := t.getD (tc.stop, 0)

end TCtx

/-- A chain of `k` jumps that each close one scope, ending at `n`: its
first node. Closing one scope per step keeps the graph machine in step
with the flat machine, which ends one block's objects per step. -/
def chain : Nat → Node → M Node
  | 0, n => pure n
  | k + 1, n => do emit (.jump 1 (← chain k n))

/-- A jump from `ctx` to `t` (or to `ctx.stop`), closing the scopes in
between. -/
def jumpTo (ctx : TCtx) (t : Option Target) : M Node :=
  chain (ctx.depth - (ctx.target t).2) (ctx.target t).1

/-- Code continuing at `nxt`: its entry node. -/
def trCode (c : Code) (nxt : Node) : M Node :=
  match c with
  | .skip => pure nxt
  | .instr i => emit (.op i nxt)
  | .seq c1 c2 => do trCode c1 (← trCode c2 nxt)
  | .ite t c1 c2 => do
    let n1 ← trCode c1 nxt
    let n2 ← trCode c2 nxt
    emit (.cond t n1 n2)
  | .exit t => emit (.exit t)

/-- Code testing the temporary `t`: run `c`, then continue at `s1` if `t`
is non-zero, else at `s2`. Its entry node. -/
def trCond (c : Code) (t : Temp) (s1 s2 : Node) : M Node := do
  trCode c (← emit (.cond t s1 s2))

/-- Optional code continuing at `nxt`. -/
def trOptCode : Option Code → Node → M Node
  | some c, nxt => trCode c nxt
  | none, nxt => pure nxt

/-- The optional test of a `for` loop: continue at `nb` while it holds,
else at `nxt`. -/
def trTest : Option (Code × Temp) → Node → Node → M Node
  | some (c, t), nb, nxt => trCond c t nb nxt
  | none, nb, _ => pure nb

/-- The named labels of a statement. -/
def namedLabels : Flat.Stmt → List Ident
  | .labeled (.named l) s => l :: namedLabels s
  | .labeled _ s => namedLabels s
  | .seq s1 s2 | .ite _ _ s1 s2 => namedLabels s1 ++ namedLabels s2
  | .while _ _ b | .doWhile b _ _ | .for _ _ b | .block _ b | .switch _ _ _ b => namedLabels b
  | _ => []

/-- Reserve a `goto` target for each label caught by a statement. -/
def catchTargets : List Ident → M (List (Ident × Node))
  | [] => pure []
  | l :: ls => do
    let n ← reserve
    return (l, n) :: (← catchTargets ls)

/-- The label a labelled statement catches. -/
def labelCatch : Label → List Ident
  | .named x => [x]
  | _ => []

/-- Fill in the reserved targets from the seek points. -/
def fillTargets (seeks : List (Label × Node)) : List (Ident × Node) → M Unit
  | [] => pure ()
  | (l, n) :: ts => do
    match seeks.lookup (.named l) with
    | some s => patch n (.jump 0 s)
    | none => pure ()
    fillTargets seeks ts

/-- Seek points behind an `enter` for each. -/
def enterSeeks (decls : List (Ident × safecc.C.CType)) :
    List (Label × Node) → M (List (Label × Node))
  | [] => pure []
  | (l, n) :: r => do
    let e ← emit (.enter decls n)
    return (l, e) :: (← enterSeeks decls r)

/-- The table of a `switch`: the seek points of `case` labels, in order. -/
def caseTable : List (Label × Node) → List (Int × Node)
  | [] => []
  | (.caseOf v, n) :: r => (v, n) :: caseTable r
  | _ :: r => caseTable r

/-- Seek points that escape a `switch`: those of named labels. -/
def namedSeeks : List (Label × Node) → List (Label × Node)
  | [] => []
  | (.named l, n) :: r => (.named l, n) :: namedSeeks r
  | _ :: r => namedSeeks r

/-- Translate `s`, continuing at `nxt`: its entry node and its seek
points. -/
def trStmt (ctx : TCtx) (s : Flat.Stmt) (nxt : Node) : M (Node × List (Label × Node)) :=
  match s with
  | .skip => pure (nxt, [])
  | .code c => do return (← trCode c nxt, [])
  | .seq s1 s2 => do
    let ts ← catchTargets (namedLabels s)
    let ctx' := ctx.push ts
    let (n2, k2) ← trStmt ctx' s2 nxt
    let (n1, k1) ← trStmt ctx' s1 n2
    fillTargets (k1 ++ k2) ts
    return (n1, k1 ++ k2)
  | .ite c t s1 s2 => do
    let ts ← catchTargets (namedLabels s)
    let ctx' := ctx.push ts
    let (n1, k1) ← trStmt ctx' s1 nxt
    let (n2, k2) ← trStmt ctx' s2 nxt
    let e ← trCond c t n1 n2
    fillTargets (k1 ++ k2) ts
    return (e, k1 ++ k2)
  | .while c t body => do
    let back ← reserve
    let (nb, kb) ← trStmt (ctx.loop nxt back) body back
    let e ← trCond c t nb nxt
    patch back (.jump 0 e)
    return (e, kb)
  | .doWhile body c t => do
    let test ← reserve
    let ce ← trCode c test
    let (nb, kb) ← trStmt (ctx.loop nxt ce) body ce
    patch test (.cond t nb nxt)
    return (nb, kb)
  | .for cond st body => do
    let back ← reserve
    let se ← trOptCode st back
    let (nb, kb) ← trStmt (ctx.loop nxt se) body se
    let e ← trTest cond nb nxt
    patch back (.jump 0 e)
    return (e, kb)
  | .break => do return (← jumpTo ctx ctx.brk, [])
  | .continue => do return (← jumpTo ctx ctx.cont, [])
  | .return none => do
    let r ← emit (.ret none)
    return (← chain ctx.depth r, [])
  | .return (some (c, t)) => do
    let r ← emit (.ret (some t))
    return (← trCode c (← chain ctx.depth r), [])
  | .block decls body => do
    let out ← emit (.jump 1 nxt)
    let (nb, kb) ← trStmt ctx.deeper body out
    let e ← emit (.enter decls nb)
    return (e, ← enterSeeks decls kb)
  | .labeled l s1 => do
    let ts ← catchTargets (labelCatch l)
    let ctx' := ctx.push ts
    let (n, k) ← trStmt ctx' s1 nxt
    fillTargets ((l, n) :: k) ts
    return (n, (l, n) :: k)
  | .switch _ c t body => do
    -- the body is entered only through its labels
    let (_, kb) ← trStmt (ctx.withBrk nxt) body nxt
    let dflt := (kb.lookup .defaultCase).getD nxt
    let e ← trCode c (← emit (.jumpTable t (caseTable kb) dflt))
    return (e, namedSeeks kb)
  | .goto l => do return (← jumpTo ctx (ctx.gotos.lookup l), [])
  | .uninit x ty => do return (← emit (.uninit x ty nxt), [])

/-! For the compiled compiler: `trStmt` collects the named labels of a
statement at every statement that contains it, which takes time quadratic in
the length of a block. Most functions have none, and `trStmtNL` is for them. -/

/-- `trStmt` for a statement without named labels. -/
def trStmtNL (ctx : TCtx) (s : Flat.Stmt) (nxt : Node) : M (Node × List (Label × Node)) :=
  match s with
  | .skip => pure (nxt, [])
  | .code c => do return (← trCode c nxt, [])
  | .seq s1 s2 => do
    let (n2, k2) ← trStmtNL ctx s2 nxt
    let (n1, k1) ← trStmtNL ctx s1 n2
    return (n1, k1 ++ k2)
  | .ite c t s1 s2 => do
    let (n1, k1) ← trStmtNL ctx s1 nxt
    let (n2, k2) ← trStmtNL ctx s2 nxt
    let e ← trCond c t n1 n2
    return (e, k1 ++ k2)
  | .while c t body => do
    let back ← reserve
    let (nb, kb) ← trStmtNL (ctx.loop nxt back) body back
    let e ← trCond c t nb nxt
    patch back (.jump 0 e)
    return (e, kb)
  | .doWhile body c t => do
    let test ← reserve
    let ce ← trCode c test
    let (nb, kb) ← trStmtNL (ctx.loop nxt ce) body ce
    patch test (.cond t nb nxt)
    return (nb, kb)
  | .for cond st body => do
    let back ← reserve
    let se ← trOptCode st back
    let (nb, kb) ← trStmtNL (ctx.loop nxt se) body se
    let e ← trTest cond nb nxt
    patch back (.jump 0 e)
    return (e, kb)
  | .break => do return (← jumpTo ctx ctx.brk, [])
  | .continue => do return (← jumpTo ctx ctx.cont, [])
  | .return none => do
    let r ← emit (.ret none)
    return (← chain ctx.depth r, [])
  | .return (some (c, t)) => do
    let r ← emit (.ret (some t))
    return (← trCode c (← chain ctx.depth r), [])
  | .block decls body => do
    let out ← emit (.jump 1 nxt)
    let (nb, kb) ← trStmtNL ctx.deeper body out
    let e ← emit (.enter decls nb)
    return (e, ← enterSeeks decls kb)
  | .labeled l s1 => do
    let ts ← catchTargets (labelCatch l)
    let ctx' := ctx.push ts
    let (n, k) ← trStmtNL ctx' s1 nxt
    fillTargets ((l, n) :: k) ts
    return (n, (l, n) :: k)
  | .switch _ c t body => do
    -- the body is entered only through its labels
    let (_, kb) ← trStmtNL (ctx.withBrk nxt) body nxt
    let dflt := (kb.lookup .defaultCase).getD nxt
    let e ← trCode c (← emit (.jumpTable t (caseTable kb) dflt))
    return (e, namedSeeks kb)
  | .goto l => do return (← jumpTo ctx (ctx.gotos.lookup l), [])
  | .uninit x ty => do return (← emit (.uninit x ty nxt), [])

theorem catch_nil : catchTargets [] = pure [] := rfl

theorem push_nil (ctx : TCtx) : ctx.push [] = ctx := by
  simp [TCtx.push]

theorem trStmtNL_eq (s : Flat.Stmt) : ∀ (ctx : TCtx) (nxt : Node), namedLabels s = [] →
    trStmtNL ctx s nxt = trStmt ctx s nxt := by
  induction s with
  | seq s1 s2 ih1 ih2 =>
    intro ctx nxt h
    have h' := h
    simp only [namedLabels, List.append_eq_nil_iff] at h'
    simp only [trStmtNL, trStmt, h, catch_nil, push_nil, pure_bind, fillTargets, ih1 _ _ h'.1,
      ih2 _ _ h'.2]
  | ite c t s1 s2 ih1 ih2 =>
    intro ctx nxt h
    have h' := h
    simp only [namedLabels, List.append_eq_nil_iff] at h'
    simp only [trStmtNL, trStmt, h, catch_nil, push_nil, pure_bind, fillTargets, ih1 _ _ h'.1,
      ih2 _ _ h'.2]
  | labeled l s ih =>
    intro ctx nxt h
    cases l with
    | named x => cases h
    | _ => simp only [trStmtNL, trStmt, ih _ _ h]
  | «while» c t b ih => intro ctx nxt h; simp only [trStmtNL, trStmt, ih _ _ h]
  | doWhile b c t ih => intro ctx nxt h; simp only [trStmtNL, trStmt, ih _ _ h]
  | «for» c st b ih => intro ctx nxt h; simp only [trStmtNL, trStmt, ih _ _ h]
  | block d b ih => intro ctx nxt h; simp only [trStmtNL, trStmt, ih _ _ h]
  | switch k c t b ih => intro ctx nxt h; simp only [trStmtNL, trStmt, ih _ _ h]
  | «return» e =>
    intro ctx nxt _
    cases e with
    | none => rfl
    | some e => rfl
  | _ => intro ctx nxt _; rfl

/-- `trStmt`, with `trStmtNL` where it serves. -/
def trStmtFast (ctx : TCtx) (s : Flat.Stmt) (nxt : Node) : M (Node × List (Label × Node)) :=
  if (namedLabels s).isEmpty then trStmtNL ctx s nxt else trStmt ctx s nxt

@[csimp] theorem trStmt_eq_fast : @trStmt = @trStmtFast := by
  funext ctx s nxt
  unfold trStmtFast
  split
  · rename_i h
    exact (trStmtNL_eq s ctx nxt (List.isEmpty_iff.1 h)).symm
  · rfl

/-- Translate a function body. -/
def trBody (s : Flat.Stmt) : Graph :=
  let (e, code) := (do
    let r ← emit (.ret none)
    let u ← emit .unreachable
    let (e, _) ← trStmt { stop := u } s r
    return e : M Node).run #[]
  { code, entry := e }

def trFun (f : Fun Flat.Stmt) : Fun Graph := { f with body := trBody f.body }

def trProg (p : Prog Flat.Stmt) : Prog Graph := { p with funs := p.funs.map trFun }

end safecc.Compiler.CfgGen
