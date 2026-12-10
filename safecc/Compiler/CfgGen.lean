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
in between.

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

/-- A jump from `ctx` to `t`, closing the scopes in between. -/
def jumpTo (ctx : TCtx) : Option Target → M Node
  | some (n, d) => emit (.jump (ctx.depth - d) n)
  | none => emit .unreachable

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

/-- The named labels of a statement. -/
def namedLabels : Flat.Stmt → List Ident
  | .labeled (.named l) s => l :: namedLabels s
  | .labeled _ s => namedLabels s
  | .seq s1 s2 | .ite _ _ s1 s2 => namedLabels s1 ++ namedLabels s2
  | .while _ _ b | .doWhile b _ _ | .for _ _ b | .block _ b | .switch _ _ _ b => namedLabels b
  | _ => []

/-- Reserve a `goto` target for each label caught by a statement. -/
def catchTargets (ls : List Ident) : M (List (Ident × Node)) :=
  ls.mapM fun l => do return (l, ← reserve)

/-- Fill in the reserved targets from the seek points. -/
def fillTargets (ts : List (Ident × Node)) (seeks : List (Label × Node)) : M Unit :=
  ts.forM fun (l, n) =>
    match seeks.lookup (.named l) with
    | some s => patch n (.jump 0 s)
    | none => pure ()

/-- Seek points behind an `enter` for each. -/
def enterSeeks (decls : List (Ident × safecc.C.CType)) (seeks : List (Label × Node)) :
    M (List (Label × Node)) :=
  seeks.mapM fun (l, n) => do return (l, ← emit (.enter decls n))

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
    let ctx' := { ctx with gotos := ts.map (fun (l, n) => (l, (n, ctx.depth))) ++ ctx.gotos }
    let (n2, k2) ← trStmt ctx' s2 nxt
    let (n1, k1) ← trStmt ctx' s1 n2
    fillTargets ts (k1 ++ k2)
    return (n1, k1 ++ k2)
  | .ite c t s1 s2 => do
    let ts ← catchTargets (namedLabels s)
    let ctx' := { ctx with gotos := ts.map (fun (l, n) => (l, (n, ctx.depth))) ++ ctx.gotos }
    let (n1, k1) ← trStmt ctx' s1 nxt
    let (n2, k2) ← trStmt ctx' s2 nxt
    let e ← trCode c (← emit (.cond t n1 n2))
    fillTargets ts (k1 ++ k2)
    return (e, k1 ++ k2)
  | .while c t body => do
    let back ← reserve
    let (nb, kb) ← trStmt { ctx with brk := some (nxt, ctx.depth), cont := some (back, ctx.depth) }
      body back
    let e ← trCode c (← emit (.cond t nb nxt))
    patch back (.jump 0 e)
    return (e, kb)
  | .doWhile body c t => do
    let test ← reserve
    let ce ← trCode c test
    let (nb, kb) ← trStmt { ctx with brk := some (nxt, ctx.depth), cont := some (ce, ctx.depth) }
      body ce
    patch test (.cond t nb nxt)
    return (nb, kb)
  | .for cond st body => do
    let back ← reserve
    let se ← match st with
      | some c => trCode c back
      | none => pure back
    let (nb, kb) ← trStmt { ctx with brk := some (nxt, ctx.depth), cont := some (se, ctx.depth) }
      body se
    let e ← match cond with
      | some (c, t) => do trCode c (← emit (.cond t nb nxt))
      | none => pure nb
    patch back (.jump 0 e)
    return (e, kb)
  | .break => do return (← jumpTo ctx ctx.brk, [])
  | .continue => do return (← jumpTo ctx ctx.cont, [])
  | .return none => do return (← emit (.ret none), [])
  | .return (some (c, t)) => do return (← trCode c (← emit (.ret (some t))), [])
  | .block decls body => do
    let out ← emit (.jump 1 nxt)
    let (nb, kb) ← trStmt { ctx with depth := ctx.depth + 1 } body out
    let e ← emit (.enter decls nb)
    return (e, ← enterSeeks decls kb)
  | .labeled l s1 => do
    let ts ← match l with
      | .named x => catchTargets [x]
      | _ => pure []
    let ctx' := { ctx with gotos := ts.map (fun (l, n) => (l, (n, ctx.depth))) ++ ctx.gotos }
    let (n, k) ← trStmt ctx' s1 nxt
    fillTargets ts ((l, n) :: k)
    return (n, (l, n) :: k)
  | .switch _ c t body => do
    -- the body is entered only through its labels
    let (_, kb) ← trStmt { ctx with brk := some (nxt, ctx.depth) } body nxt
    let dflt := (kb.lookup .defaultCase).getD nxt
    let e ← trCode c (← emit (.jumpTable t (caseTable kb) dflt))
    return (e, namedSeeks kb)
  | .goto l => do return (← jumpTo ctx (ctx.gotos.lookup l), [])
  | .uninit x ty => do return (← emit (.uninit x ty nxt), [])

/-- Translate a function body. -/
def trBody (s : Flat.Stmt) : Graph :=
  let (e, code) := (do
    let r ← emit (.ret none)
    let (e, _) ← trStmt {} s r
    return e : M Node).run #[]
  { code, entry := e }

def trFun (f : Fun Flat.Stmt) : Fun Graph := { f with body := trBody f.body }

def trProg (p : Prog Flat.Stmt) : Prog Graph := { p with funs := p.funs.map trFun }

end safecc.Compiler.CfgGen
